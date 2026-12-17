module
public import Proofs.ProgressBase
public import Proofs.TypeSound.Main5

/-! Progress for `given`: the argument, the supplied value, the fallback, `present`.

The walks to the instances that a supplied value names are those of `ReadsSupExists`, with the
premises restricted to the paths the value names: a walk reads only the places on the way to such a
path, and only those are lower than the `given`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- What the walk to the instance at a path needs of the rules of the memo: the outcome of an
application obeys its rule, and so does the outcome of a `given` of a member with no argument that
the request gives rows (of a member of a type of rows), or that has no request value and no
fallback. A memo whose outcomes all obey their rules has it (`WalkRules.of_rules`). -/
def WalkRules (c : Ctx) (M : Memo) : Prop :=
  (∀ (Φ : Frame) (f n : Nat) (args : List (Nat × Expr)) (o : Outcome),
    M ⟨Φ, .apply f n args⟩ = some o → ∃ rs, Step c M ⟨Φ, .apply f n args⟩ rs o) ∧
  ∀ (Φ : Frame) (l : Nat) (fb : Option Expr) (o : Outcome), M ⟨Φ, .given l fb⟩ = some o →
    Φ.instance.argument l = none →
    ((∃ k, c.req (Φ.instance.path ++ [.label l]) = some (.rows k)) ∨
      (c.req (Φ.instance.path ++ [.label l]) = none ∧ fb = none)) →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[Φ.instance.definition]? = some D ∧
      D.member l = some m ∧ m.expr = .given l fb ∧
      ((∃ k, c.req (Φ.instance.path ++ [.label l]) = some (.rows k)) →
        ∃ dd, m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))) →
    ∃ rs, Step c M ⟨Φ, .given l fb⟩ rs o

theorem WalkRules.of_rules {c : Ctx} {M : Memo}
    (h : ∀ π o, M π = some o → ∃ rs, Step c M π rs o) : WalkRules c M :=
  ⟨fun _ _ _ _ o ho => h _ o ho, fun _ _ _ o ho _ _ _ => h _ o ho⟩

section Restricted

variable {c : Ctx} {A : Annotations} {M : Memo}

theorem instanceAt_exists_aux' (hS : StructuralSetup c A)
    (hRules : WalkRules c M)
    (Pf : Key → Prop) (hpc : ∀ p r, Pf (p ++ r) → Pf p)
    (hApp : ∀ p i rs n l f args, Pf (p ++ [.application n]) → InstanceAt c M p i rs →
      c.evidence.application i.definition n = some (l, .apply f n args) →
      ∃ o, M ⟨i.frameOf l, .apply f n args⟩ = some o)
    (hRow : ∀ p i rs l j D m, Pf (p ++ [.label l, .position j]) → InstanceAt c M p i rs →
      c.prog.definitions[i.definition]? = some D → D.member l = some m →
      ((∃ k, c.req (p ++ [.label l]) = some (.rows k)) ∨ (c.req (p ++ [.label l]) = none ∧ m.expr = .given l none)) →
      i.argument l = none →
      ∃ o, M ⟨i.frame l, m.expr⟩ = some o)
    {q : Key} {d : Nat} (hsite : Site c.prog c.evidence q d) :
    Pf q → c.PathMade q → ∃ i rs, InstanceAt c M q i rs ∧ i.definition = d ∧ i.path = q ∧
      ∀ l t, i.argument l = some t → c.evidence.Sealed q l := by
  induction hsite with
  | root =>
    intro _ _
    refine ⟨.mk c.prog.root [] [], [], InstanceAt.root rfl, rfl, rfl, ?_⟩
    intro l t ht
    simp [Instance.argument, Instance.arguments] at ht
  | @app p d' n f args hp ha ih =>
    intro hpf hm
    have hm' : c.PathMade p := by
      intro q' l j rest h
      exact hm q' l j (rest ++ [.application n]) (by rw [h]; simp)
    obtain ⟨i, rs, hi, hid, hip, hsealed⟩ := ih (hpc p [.application n] hpf) hm'
    obtain ⟨l0, ha0⟩ := ha
    have happ : c.evidence.application i.definition n = some (l0, .apply f n args) := by
      rw [hid]; exact ha0
    obtain ⟨o, ho⟩ := hApp p i rs n l0 f args hpf hi happ
    obtain ⟨rs', hst⟩ := hRules.1 _ _ _ _ _ ho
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
    intro hpf hmade
    have hm' : c.PathMade p := by
      intro q' l' j' rest h
      exact hmade q' l' j' (rest ++ [.label l, .position j]) (by rw [h]; simp)
    obtain ⟨i, rs, hi, hid, hip, hsealed⟩ := ih (hpc p [.label l, .position j] hpf) hm'
    obtain ⟨n, hn, hjn⟩ := hmade p l j [] (by simp)
    have hDi : c.prog.definitions[i.definition]? = some D := by rw [hid]; exact hD
    have harg0 : i.argument l = none := by
      have hkey := hS.intake.legal (p ++ [.label l]) (by rw [hn]; simp)
      obtain ⟨p', l', d'', D', m', hk, hsite', -, -, -, -, hseal⟩ := hkey
      obtain ⟨rfl, hl'⟩ := List.append_inj' hk (by simp)
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
      subst hl'
      cases ha : i.argument l with
      | none => rfl
      | some t => exact (hseal (hsealed l t ha)).elim
    obtain ⟨o, ho⟩ := hRow p i rs l j D m hpf hi hDi hm (Or.inl ⟨n, by rw [hn]⟩) harg0
    have hmok := ((hS.typed.2.2 d' D hD).2.1 m (List.mem_of_find?_eq_some hm))
    have hlab : ∀ l' fb, m.expr = .given l' fb → l' = m.label := hmok.2.2.2.2.2.1
    have hml : m.label = l := by simpa using List.find?_some hm
    have hkey := hS.intake.legal (p ++ [.label l]) (by rw [hn]; simp)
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
    have hreq : c.req ((i.frame l'').instance.path ++ [.label l'']) = some (.rows n) := by
      show c.req (i.path ++ [.label l'']) = _
      rw [hip]; exact hn
    have hnone : (i.frame l'').instance.argument l'' = none := by
      cases ha : i.argument l'' with
      | none => exact ha
      | some t => exact (hseal (hsealed l'' t ha)).elim
    have ho' := ho
    rw [hfb] at ho'
    obtain ⟨rs', hst⟩ := hRules.2 _ _ _ _ ho' hnone (Or.inl ⟨n, hreq⟩) ⟨D, m, hDi, hm, hfb, fun _ => ⟨f, ht⟩⟩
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

theorem pathRead_exists' (hS : StructuralSetup c A)
    (hRules : WalkRules c M)
    (Pf : Key → Prop) (hpc : ∀ p r, Pf (p ++ r) → Pf p)
    (hApp : ∀ p i rs n l f args, Pf (p ++ [.application n]) → InstanceAt c M p i rs →
      c.evidence.application i.definition n = some (l, .apply f n args) →
      ∃ o, M ⟨i.frameOf l, .apply f n args⟩ = some o)
    (hRow : ∀ p i rs l j D m, Pf (p ++ [.label l, .position j]) → InstanceAt c M p i rs →
      c.prog.definitions[i.definition]? = some D → D.member l = some m →
      ((∃ k, c.req (p ++ [.label l]) = some (.rows k)) ∨ (c.req (p ++ [.label l]) = none ∧ m.expr = .given l none)) →
      i.argument l = none →
      ∃ o, M ⟨i.frame l, m.expr⟩ = some o)
    {q : Key} {d : Nat} (hq : c.evidence.site q = some d) (hpf : Pf q)
    (hm : c.PathMade q ∨ c.PathPending q) : ∃ o rs, PathRead c M q o rs := by
  rcases hm with hm | ⟨q', l, j, rest, d', D, m, hq', hmq', hnone, hsite, hD, hmem, hg, hseal⟩
  · obtain ⟨i, rs, h, -⟩ :=
      instanceAt_exists_aux' hS hRules Pf hpc hApp hRow (((Ctx.sitesRight c) q d).mp hq) hpf hm
    exact ⟨_, _, PathRead.inst h hm⟩
  · have hpq : Pf (q' ++ [.label l, .position j]) := hpc _ rest (hq' ▸ hpf)
    have hpq' : Pf q' := hpc _ [.label l, .position j] hpq
    obtain ⟨i, rs, hi, hid, hip, hsealed⟩ :=
      instanceAt_exists_aux' hS hRules Pf hpc hApp hRow (((Ctx.sitesRight c) q' d').mp hsite) hpq' hmq'
    have hDi : c.prog.definitions[i.definition]? = some D := by rw [hid]; exact hD
    have hnoarg : i.argument l = none := by
      cases ha : i.argument l with
      | none => rfl
      | some t => exact (hseal (hsealed l t ha)).elim
    obtain ⟨o, ho⟩ := hRow q' i rs l j D m hpq hi hDi hmem (Or.inr ⟨hnone, hg⟩) hnoarg
    rw [hg] at ho
    have hreq : c.req (i.path ++ [.label l]) = none := by rw [hip]; exact hnone
    obtain ⟨rs', hst⟩ := hRules.2 _ _ _ _ ho hnoarg (Or.inr ⟨hreq, rfl⟩) ⟨D, m, hDi, hmem, hg, fun ⟨k, hk⟩ => by
      rw [show (i.frame l).instance.path = i.path from rfl, hreq] at hk; cases hk⟩
    cases hst with
    | givenBound hb => rw [show (i.frame l).instance = i from rfl, hnoarg] at hb; cases hb
    | givenSupplied hb hD2 hm2 hr h => rw [show (i.frame l).instance.path = i.path from rfl, hreq] at hr; cases hr
    | givenPresent hb hr => exact ⟨_, _, PathRead.missing hi hmq' hDi hmem hg hnoarg hnone hq' (by rw [hg]; exact ho)⟩

theorem pathsReadW_exists'' (hS : StructuralSetup c A)
    (hRules : WalkRules c M)
    (Pf : Key → Prop) (hpc : ∀ p r, Pf (p ++ r) → Pf p)
    (hApp : ∀ p i rs n l f args, Pf (p ++ [.application n]) → InstanceAt c M p i rs →
      c.evidence.application i.definition n = some (l, .apply f n args) →
      ∃ o, M ⟨i.frameOf l, .apply f n args⟩ = some o)
    (hRow : ∀ p i rs l j D m, Pf (p ++ [.label l, .position j]) → InstanceAt c M p i rs →
      c.prog.definitions[i.definition]? = some D → D.member l = some m →
      ((∃ k, c.req (p ++ [.label l]) = some (.rows k)) ∨ (c.req (p ++ [.label l]) = none ∧ m.expr = .given l none)) →
      i.argument l = none →
      ∃ o, M ⟨i.frame l, m.expr⟩ = some o)
    (w : Outcome) (qs : List Key) (hq : ∀ q ∈ qs, ∃ d, c.evidence.site q = some d)
    (hP : ∀ q ∈ qs, Pf q) :
    ∃ os rr, PathsReadW c M w qs os rr := by
  induction qs with
  | nil => exact ⟨[], [], PathsReadW.nil⟩
  | cons q rest ih =>
    obtain ⟨os, rr, hos⟩ := ih (fun q' h => hq q' (by simp [h])) (fun q' h => hP q' (by simp [h]))
    by_cases hok : c.PathMade q ∨ c.PathPending q
    · obtain ⟨d, hd⟩ := hq q (by simp)
      obtain ⟨o, r, ho⟩ := pathRead_exists' hS hRules Pf hpc hApp hRow hd (hP q (by simp)) hok
      exact ⟨o :: os, r ++ rr, PathsReadW.read hok ho hos⟩
    · exact ⟨w :: os, rr, PathsReadW.wrong hok hos⟩

/-- The sizes of the units that a supplied amount names, in the instances at the paths it names, as
`SizesDefined`, restricted to the units the amount names (`SzD`). -/
def SizesDefinedOn (c : Ctx) (M : Memo) (d l : Nat) (SzD : Key → Nat → Nat → Prop) : Prop :=
  ∀ (q : Key) (j : Instance) (rs : List Place) (m u dd : Nat) (e : Expr),
    SzD q m u → InstanceAt c M q j rs → c.evidence.site q = some dd →
    (c.prog.definitions[dd]?).bind (·.size m u) = some e →
    c.evidence.unit dd m u < c.evidence.member d l →
    ∃ o, M ⟨j.sizeFrame, .sizeOf m u⟩ = some o ∧
      ∀ v, o = .val v → ∃ x, scaleFactor v = some x

theorem readsSup_amount_exists' {c : Ctx} {A : Annotations} {M : Memo}
    (hS : StructuralSetup c A)
    (hRules : WalkRules c M)
    (Pf : Key → Prop) (hpc : ∀ p r, Pf (p ++ r) → Pf p) (SzD : Key → Nat → Nat → Prop)
    (hApp : ∀ p i rs n l f args, Pf (p ++ [.application n]) → InstanceAt c M p i rs →
      c.evidence.application i.definition n = some (l, .apply f n args) →
      ∃ o, M ⟨i.frameOf l, .apply f n args⟩ = some o)
    (hRow : ∀ p i rs l j D m, Pf (p ++ [.label l, .position j]) → InstanceAt c M p i rs →
      c.prog.definitions[i.definition]? = some D → D.member l = some m →
      ((∃ k, c.req (p ++ [.label l]) = some (.rows k)) ∨ (c.req (p ++ [.label l]) = none ∧ m.expr = .given l none)) →
      i.argument l = none →
      ∃ o, M ⟨i.frame l, m.expr⟩ = some o)
    (Φ : Frame) (i : Instance) (l : Nat) (Tm : Ty) (hsz : SizesDefinedOn c M i.definition l SzD)
    {M' : Meas} {n : ℚ} {fs : List (Key × Nat × Nat × Int)}
    (hP : ∀ f ∈ fs, Pf f.1 ∧ SzD f.1 f.2.1 f.2.2.1)
    (hs : Shape c i.definition l (.elem (.measure M')) (.amount n fs)) :
    ∃ rr o, ReadsSup c M Φ i l Tm (.elem (.measure M')) (.amount n fs) rr o := by
  have hs' := hs
  cases hs with
  | amount hfit hne hu hd =>
    have hsite : ∀ q ∈ fs.map (·.1), ∃ dd, c.evidence.site q = some dd := by
      intro q hq
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
      obtain ⟨dd, e, hsd, -⟩ := hu f hf
      exact ⟨dd, hsd⟩
    obtain ⟨os, rj, hj⟩ := pathsReadW_exists'' hS hRules Pf hpc hApp hRow (c.raise Φ (.shape Tm))
      _ hsite (by
        intro q hq
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
        exact (hP f hf).1)
    have hwv : ∃ S h', c.raise Φ (.shape Tm) = .violation S h' := ⟨_, _, rfl⟩
    have hlen : os.length = fs.length := by simpa using pathsReadW_length hj
    have hinst := pathsReadW_inst (g := fun f : Key × Nat × Nat × Int => f.1) hwv hj
    have hvals := pathsReadW_vals hj hwv
    have hdef : ∀ p ∈ sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os, ∃ o, M p = some o ∧
        ∀ v, o = .val v → ∃ x, scaleFactor v = some x := by
      intro p hp
      obtain ⟨f, j, hmem, rfl⟩ :=
        mem_sizePlaces_fs (g := fun f : Key × Nat × Nat × Int => (f.2.1, f.2.2.1)) hp
      obtain ⟨rs, hrs⟩ := hinst f j hmem
      obtain ⟨dd, e, hsd, he, hr⟩ := hu f (List.of_mem_zip hmem).1
      exact hsz f.1 j rs f.2.1 f.2.2.1 dd e (hP f (List.of_mem_zip hmem).1).2 hrs hsd he hr
    obtain ⟨osS, hG⟩ := gets_exists fun p hp => (hdef p hp).imp fun o h => h.1
    have hnumS : ∀ o ∈ osS, ∀ v, o = .val v → ∃ x, scaleFactor v = some x := by
      intro o ho v hv
      obtain ⟨p, hp, hm⟩ := hG.mem_out o ho
      obtain ⟨o', hm', hn⟩ := hdef p hp
      rw [hm] at hm'
      cases hm'
      exact hn v hv
    have hex : ∃ o, strict (os ++ osS) (fun vs => suppliedOut c Φ (fs.map fun f => (f.2.1, f.2.2.1)) n
        (fs.map fun f => f.2.2.2) (c.prog.factorsDim fs) (vs.drop fs.length)) = some o := by
      apply strict_exists
      intro vs hvs
      rw [List.mapM_append] at hvs
      cases h1 : os.mapM Outcome.value? with
      | none => simp [h1] at hvs
      | some vs1 =>
        cases h2 : osS.mapM Outcome.value? with
        | none => simp [h1, h2] at hvs
        | some vs2 =>
          simp [h1, h2] at hvs
          subst hvs
          have hl1 : vs1.length = fs.length := (mapM_value h1).1.trans hlen
          rw [List.drop_left' hl1]
          have hall : ∀ o ∈ os, ∃ j, o = .val (.inst j) := by
            intro o ho
            obtain ⟨v, rfl⟩ := mapM_value_all h1 o ho
            rcases hvals _ ho with h | ⟨S, h', h⟩
            · exact h
            · simp at h
          refine suppliedOut_isSome (by simp) ?_ ?_
          · intro v hv
            exact hnumS _ ((mapM_value h2).2 v hv) v rfl
          · rw [(mapM_value h2).1, hG.length_eq]
            simpa using sizePlaces_length (names := fs.map fun f => (f.2.1, f.2.2.1)) (os := os)
              (by simpa using hlen) hall
    obtain ⟨o, ho⟩ := hex
    exact ⟨_, o, ReadsSup.amount hs' hj hG ho⟩

theorem readsSup_exists' {c : Ctx} {A : Annotations} {M : Memo}
    (hS : StructuralSetup c A)
    (hRules : WalkRules c M)
    (Pf : Key → Prop) (hpc : ∀ p r, Pf (p ++ r) → Pf p) (SzD : Key → Nat → Nat → Prop)
    (hApp : ∀ p i rs n l f args, Pf (p ++ [.application n]) → InstanceAt c M p i rs →
      c.evidence.application i.definition n = some (l, .apply f n args) →
      ∃ o, M ⟨i.frameOf l, .apply f n args⟩ = some o)
    (hRow : ∀ p i rs l j D m, Pf (p ++ [.label l, .position j]) → InstanceAt c M p i rs →
      c.prog.definitions[i.definition]? = some D → D.member l = some m →
      ((∃ k, c.req (p ++ [.label l]) = some (.rows k)) ∨ (c.req (p ++ [.label l]) = none ∧ m.expr = .given l none)) →
      i.argument l = none →
      ∃ o, M ⟨i.frame l, m.expr⟩ = some o)
    (Φ : Frame) (i : Instance) (l : Nat) (Tm : Ty) (hsz : SizesDefinedOn c M i.definition l SzD) :
    ∀ (n : Nat) (rv : ReqVal) (T : Ty), sizeOf rv < n →
      (∀ n' fs, rv.HasAmount n' fs → ∀ f ∈ fs, Pf f.1 ∧ SzD f.1 f.2.1 f.2.2.1) →
      ∃ rr o, ReadsSup c M Φ i l Tm T rv rr o := by
  intro n
  induction n with
  | zero => intro rv T h; omega
  | succ n ih =>
    intro rv T hn hP
    by_cases hsh : Shape c i.definition l T rv
    · have hsh' := hsh
      cases hsh with
      | boolean => exact ⟨[], _, ReadsSup.bool⟩
      | number h => exact ⟨[], _, ReadsSup.num h⟩
      | text h hs => exact ⟨[], _, ReadsSup.text hsh'⟩
      | amount hfit hne hu hd =>
        rename_i n' fs' dim
        exact readsSup_amount_exists' hS hRules Pf hpc SzD hApp hRow Φ i l Tm hsz
          (hP n' fs' ReqVal.HasAmount.here) hsh'
      | ratio h =>
        rename_i n' u
        obtain ⟨r, hr⟩ : ∃ r, Op.apply c.δ .mul [.num n', .num u.size] = some r := by
          simp [Op.apply, view]
        obtain ⟨o, ho⟩ : ∃ o, (primOut c Φ .mul [.num n', .num u.size]).map (fun r : Outcome => match r with
            | .val (.num q) => Outcome.val (.amt q .ratio) | other => other) = some o := by
          simp only [primOut, hr, Option.map_some]
          exact ⟨_, rfl⟩
        exact ⟨[], o, ReadsSup.ratio hsh' ho⟩
      | range ha hb =>
        rename_i r a b
        have hna : sizeOf a < n := by simp at hn; omega
        have hnb : sizeOf b < n := by simp at hn; omega
        obtain ⟨ra, oa, hra⟩ := ih a (.elem r.elem) hna
          (fun n' fs h => hP n' fs (ReqVal.HasAmount.low h))
        obtain ⟨rb, ob, hrb⟩ := ih b (.elem r.elem) hnb
          (fun n' fs h => hP n' fs (ReqVal.HasAmount.high h))
        obtain ⟨o, ho⟩ : ∃ o, strict [oa, ob] rangeOut = some o := by
          refine strict_exists fun vs hvs => ?_
          obtain ⟨va, vb, -, -, rfl⟩ := mapM_value_two hvs
          exact ⟨_, rfl⟩
        exact ⟨_, o, ReadsSup.range hsh' hra hrb ho⟩
      | list he hi =>
        rename_i e items
        obtain ⟨rs, os, hos⟩ := readsItems_exists Φ i l Tm e items fun x hx =>
          ih x (.elem e) (by
            have := List.sizeOf_lt_of_mem hx
            simp at hn
            omega) (fun n' fs h => hP n' fs (ReqVal.HasAmount.item hx h))
        obtain ⟨o, ho⟩ : ∃ o, strict os (fun vs => some (.val (.list (vs.map Thunk.ready)))) = some o :=
          strict_exists fun vs _ => ⟨_, rfl⟩
        exact ⟨_, o, ReadsSup.list hsh' hos ho⟩
      | rowsInst => exact ⟨[], _, ReadsSup.rowsInst rfl⟩
      | rowsRow => exact ⟨[], _, ReadsSup.rowsRow⟩
    · exact ⟨[], _, ReadsSup.wrong hsh⟩

end Restricted

/-! ## Every place that a reading reads has an outcome in the memo -/

section Defined

variable {c : Ctx} {M : Memo}

theorem forces_defd {t : Thunk} {rs : List Place} {o : Outcome} (h : Forces M t rs o) :
    ∀ r ∈ rs, ∃ o', M r = some o' := by
  cases h with
  | ready => intro r hr; simp at hr
  | pending hm => intro r hr; simp at hr; subst hr; exact ⟨_, hm⟩

theorem gets_defd {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ r ∈ ps, ∃ o', M r = some o' := by
  induction h with
  | nil => intro r hr; simp at hr
  | cons hm _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_, hm⟩
    · exact ih r hr

theorem instanceAt_defd {p : Key} {i : Instance} {rs : List Place} (h : InstanceAt c M p i rs) :
    ∀ r ∈ rs, ∃ o', M r = some o' := by
  induction h with
  | root => intro r hr; simp at hr
  | app hi he hm hp hq ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih r hr
    · simp at hr; subst hr; exact ⟨_, hm⟩
  | row hi hD hmm hm ht hf hp hq ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact ih r hr
      · simp at hr; subst hr; exact ⟨_, hm⟩
    · exact forces_defd hf r hr

theorem pathRead_defd {q : Key} {o : Outcome} {rs : List Place} (h : PathRead c M q o rs) :
    ∀ r ∈ rs, ∃ o', M r = some o' := by
  cases h with
  | inst hi _ => exact instanceAt_defd hi
  | missing hi hm hD hmm hg hb hr hq hM =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact instanceAt_defd hi r hr
    · simp at hr; subst hr; exact ⟨_, hM⟩

theorem pathsReadW_defd {w : Outcome} {ks : List Key} {os : List Outcome} {rs : List Place}
    (h : PathsReadW c M w ks os rs) : ∀ r ∈ rs, ∃ o', M r = some o' := by
  induction h with
  | nil => intro r hr; simp at hr
  | read hok hp _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact pathRead_defd hp r hr
    · exact ih r hr
  | wrong hw _ ih => exact ih

mutual

theorem readsSup_defd {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal}
    {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o) :
    ∀ r ∈ rs, ∃ o', M r = some o' := by
  cases h with
  | wrong _ => intro r hr; simp at hr
  | bool => intro r hr; simp at hr
  | num _ => intro r hr; simp at hr
  | text _ => intro r hr; simp at hr
  | amount hs hj hg ho =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact pathsReadW_defd hj r hr
    · exact gets_defd hg r hr
  | ratio _ _ => intro r hr; simp at hr
  | range hs ha hb ho =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact readsSup_defd ha r hr
    · exact readsSup_defd hb r hr
  | list hs hr ho => exact readsItems_defd hr
  | rowsInst _ => intro r hr; simp at hr
  | rowsRow => intro r hr; simp at hr

theorem readsItems_defd {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {e : Elem}
    {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) : ∀ r ∈ rs, ∃ o', M r = some o' := by
  cases h with
  | nil => intro r hr; simp at hr
  | cons hx hr =>
    intro r hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact readsSup_defd hx r hmem
    · exact readsItems_defd hr r hmem

end

end Defined

/-! ## The places that a walk reads are framed -/

section Framing

variable {c : Ctx} {A : Annotations}

theorem lower_of_some {Lower : Place → Place → Prop} {π r : Place} {M : Memo}
    (h1 : ∀ π', ¬ Lower π' π → M π' = none) {o : Outcome} (h : M r = some o) : Lower r π := by
  by_contra hn
  rw [h1 r hn] at h
  cases h

theorem app_place_framed (hSet : StructuralSetup c A) {i : Instance} (hiT : InstTyFor .structural c.prog A i)
    {n : Nat} {l' : Option Nat} {f : Nat} {args : List (Nat × Expr)}
    (he : c.evidence.application i.definition n = some (l', .apply f n args)) :
    FramedGFor .structural c A ⟨i.frameOf l', .apply f n args⟩ := by
  obtain ⟨D, hD', rr, hrr, rfl, o, ho, hflag, hoe, -⟩ :=
    (hSet.agrees.2.2 _ _ _ _).1 he
  have hoccs : o ∈ D.occs A i.definition 0 := by
    unfold Definition.occs Definition.roots
    exact List.mem_flatMap.mpr ⟨rr.2, List.mem_map.mpr ⟨rr, hrr, rfl⟩, ho⟩
  have hocc := hSet.shaped.occOfOccs hD' hoccs hflag
  rw [hoe] at hocc
  obtain ⟨T, hTy⟩ := hSet.typed.occ hocc
    (by simp [Expr.IsSizeOf])
  have hfr : FrameTyFor .structural c.prog A (i.frameOf rr.1) ⟨i.definition, []⟩ [] := by
    cases rr.1 with
    | none => exact ((infraFor .structural).frameOfInstance c.prog A i hiT).2
    | some l => exact ((infraFor .structural).frameOfInstance c.prog A i hiT).1 l
  exact FramedG.of_typed ⟨_, _, _, _, hfr, hocc, _, hTy⟩

theorem row_place_framed (hSet : StructuralSetup c A) {i : Instance} (hiT : InstTyFor .structural c.prog A i)
    {D : Definition} {l : Nat} {m : MemberDecl} (hD : c.prog.definitions[i.definition]? = some D)
    (hmm : D.member l = some m) : FramedGFor .structural c A ⟨i.frame l, m.expr⟩ := by
  obtain ⟨hmem, -⟩ := member_mem_label hmm
  have hocc := Occ.member (P := c.prog) (A := A) hD hmem
  exact FramedG.of_typed ⟨_, _, _, _, ((infraFor .structural).frameOfInstance c.prog A i hiT).1 _, hocc, _,
    ((hSet.typed.2.2 _ D hD).2.1 m hmem).2.2.2.1⟩

theorem argument_ty {Φ : Frame} {d l : Nat} {t : Thunk} {D : Definition} {m : MemberDecl}
    (hF : FrameTyFor .structural c.prog A Φ ⟨d, []⟩ []) (hD : c.prog.definitions[d]? = some D)
    (hmem : D.member l = some m) (hb : Φ.instance.argument l = some t) :
    ThunkTyFor .structural c.prog A (Φ.instance.frame l) t m.ty (A.member Φ.instance.definition l).length := by
  obtain ⟨hw, hi, hdef, hlen0, hn0, hb0⟩ := hF
  obtain ⟨d', p, args, hΦ⟩ : ∃ d' p args, Φ.instance = .mk d' p args := by
    cases h : Φ.instance with
    | mk d' p args => exact ⟨_, _, _, rfl⟩
  rw [hΦ] at hb hi hdef ⊢
  have hd' : d' = d := hdef
  subst hd'
  unfold Instance.argument at hb
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
  have hxm := List.mem_of_find?_eq_some hx
  have hxl : x.1 = l := by simpa using List.find?_some hx
  cases hi with
  | mk hb'' hs' =>
    have := hs' x hxm D m hD (by rw [hxl]; exact hmem)
    rw [hxl] at this
    exact this

end Framing

/-! ## The step of a `given` -/

/-- What the step of a `given` reads: the member it is of, the place of an argument that is an
expression, the fallback when nothing is supplied, and the walk of a supplied value, each place read
obeying `Rd`. -/
structure GivenReads (c : Ctx) (M : Memo) (Rd : Place → Prop) (Φ : Frame) (l : Nat)
    (fb : Option Expr) : Prop where
  member : ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[Φ.instance.definition]? = some D ∧
    D.member l = some m
  argument : ∀ (e' : Expr) (Φ' : Frame), Φ.instance.argument l = some (.pending e' Φ') →
    Rd ⟨Φ', e'⟩ ∧ ∃ o, M ⟨Φ', e'⟩ = some o
  fallback : ∀ f, fb = some f → Φ.instance.argument l = none →
    c.req (Φ.instance.path ++ [.label l]) = none → Rd ⟨Φ, f⟩ ∧ ∃ o, M ⟨Φ, f⟩ = some o
  supplied : ∀ (rv : ReqVal) (D : Definition) (m : MemberDecl), Φ.instance.argument l = none →
    c.req (Φ.instance.path ++ [.label l]) = some rv →
    c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    ∃ rr o, ReadsSup c M Φ Φ.instance l m.ty m.ty rv rr o ∧ ∀ r ∈ rr, Rd r

theorem stepG_given {c : Ctx} {M : Memo} {Rd : Place → Prop} {Φ : Frame} {l : Nat}
    {fb : Option Expr} (G : GivenReads c M Rd Φ l fb) :
    ∃ rs o, Step c M ⟨Φ, .given l fb⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  obtain ⟨D, m, hD, hmem⟩ := G.member
  cases harg : Φ.instance.argument l with
  | some t =>
    cases t with
    | ready v => exact ⟨[], _, Step.givenBound harg Forces.ready, by simp⟩
    | pending e' Φ' =>
      obtain ⟨hr, o, ho⟩ := G.argument e' Φ' harg
      exact ⟨[⟨Φ', e'⟩], o, Step.givenBound harg (Forces.pending ho), by simpa using hr⟩
  | none =>
    cases hr : c.req (Φ.instance.path ++ [.label l]) with
    | none =>
      cases fb with
      | none => exact ⟨[], _, Step.givenPresent harg hr, by simp⟩
      | some e1 =>
        obtain ⟨hl, o, ho⟩ := G.fallback e1 rfl harg hr
        exact ⟨[⟨Φ, e1⟩], o, Step.givenFallback harg hr ho, by simpa using hl⟩
    | some rv =>
      obtain ⟨rr, o, hrs, hR⟩ := G.supplied rv D m harg hr hD hmem
      exact ⟨rr, o, Step.givenSupplied harg hD hmem hr hrs, hR⟩

/-- **What the step of a framed `given` reads**, from `PEnvB` and the walk of the memo. -/
theorem PEnvB.givenReads {c : Ctx} {A : Annotations} {Lower : Place → Place → Prop}
    {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place} {M : Memo}
    (E : PEnvB c A Lower Fr Inv π M) (hW : WalkRules c M) {Φ : Frame} {l : Nat}
    {fb : Option Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty}
    (hπ : π = ⟨Φ, .given l fb⟩) (h : At c A Φ (.given l fb) d Γ ns a T) :
    GivenReads c M (fun r => Lower r π ∧ Fr r) Φ l fb := by
  subst hπ
  have hAt := h
  obtain ⟨hF, hocc, ht⟩ := h
  obtain ⟨hΓ, hns, ha, D, m, hD, hm, hmexpr, hml⟩ :=
    E.setup.typed.given_root hocc
  subst hΓ hns
  have hnd := (E.setup.typed.2.2 d D hD).1.1
  have hmem : D.member l = some m := FGiven.member_eq hnd hm hml
  have hdef : Φ.instance.definition = d := by
    cases hF with
    | mk hw hi hd hl hn hb => exact hd
  have hDi : c.prog.definitions[Φ.instance.definition]? = some D := by rw [hdef]; exact hD
  obtain ⟨T', -, hP⟩ := Typed.principal ht
  cases hP with
  | given hT hfb =>
  refine ⟨⟨D, m, hDi, hmem⟩, ?_, ?_, ?_⟩
  · intro e' Φ' harg
    have hth := argument_ty hF hD hmem harg
    have hfr : FramedGFor .structural c A ⟨Φ', e'⟩ := by
      cases hth with
      | pending hf' ho ht' _ _ => exact FramedG.of_typed ⟨_, _, _, _, hf', ho, _, ht'⟩
    have hl : Lower ⟨Φ', e'⟩ ⟨Φ, .given l fb⟩ ∧ Fr ⟨Φ', e'⟩ :=
      E.spec.argument Φ l fb e' Φ' D m d ⟨d, []⟩ [] a T M E.inv E.minv hAt harg hDi hmem hth
    obtain ⟨o, ho, -⟩ := E.get hfr hl.2 hl.1
    exact ⟨hl, o, ho⟩
  · intro e1 hfb1 harg hr
    subst hfb1
    obtain ⟨pa, hpa⟩ : ∃ pa, a.parts = [pa] := by
      have hlenfb : (some e1).toList.length = a.parts.length := by
        simpa [Expr.parts] using (hocc.arity E.setup.shaped).symm
      match hpl : a.parts, hlenfb with
      | [pa], _ => exact ⟨pa, rfl⟩
    have hfr : FramedGFor .structural c A ⟨Φ, e1⟩ :=
      FramedG.of_typed ⟨d, ⟨d, []⟩, pa, [], hF, Occ.fallback hocc (by simp [hpa]), _,
        hfb e1 rfl⟩
    have hl : Lower ⟨Φ, e1⟩ ⟨Φ, .given l (some e1)⟩ ∧ Fr ⟨Φ, e1⟩ :=
      E.spec.fallback Φ l e1 d ⟨d, []⟩ [] a T M E.inv E.minv hAt harg hr
    obtain ⟨o, ho, -⟩ := E.get hfr hl.2 hl.1
    exact ⟨hl, o, ho⟩
  · intro rv D' m' harg hr hD' hm'
    rw [hDi] at hD'
    cases hD'
    rw [hmem] at hm'
    cases hm'
    have hsnd : SoundInFor .structural c A M := OkO.sound fun π' o ho => (E.memo.2 π' o ho).2
    let Pf : Key → Prop := fun q => ∃ q0, rv.NamesKey q0 ∧ q <+: q0
    let SzD : Key → Nat → Nat → Prop := fun q m u => rv.NamesUnit q m u
    have hpc : ∀ p r, Pf (p ++ r) → Pf p := fun p r ⟨q0, hq0, hpre⟩ =>
      ⟨q0, hq0, (List.prefix_append p r).trans hpre⟩
    have hApp : ∀ p i rs n l' f args, Pf (p ++ [.application n]) → InstanceAt c M p i rs →
        c.evidence.application i.definition n = some (l', .apply f n args) →
        ∃ o, M ⟨i.frameOf l', .apply f n args⟩ = some o := by
      intro p i rs n l' f args ⟨q0, hq0, hpre⟩ hi happ
      have hiT := E.setup.instanceAt (infraFor .structural).frameOfInstance (infraFor .structural).forcesTyped hsnd hi
      have hl := E.spec.suppliedApp Φ l fb rv d ⟨d, []⟩ [] a T M E.inv E.minv q0 p i rs n l' f args
        hAt E.memo harg hr hq0 hpre hi hiT happ
      obtain ⟨o, ho, -⟩ := E.get (app_place_framed E.setup hiT happ) hl.2 hl.1
      exact ⟨o, ho⟩
    have hRow : ∀ p i rs l' j D' m', Pf (p ++ [.label l', .position j]) → InstanceAt c M p i rs →
        c.prog.definitions[i.definition]? = some D' → D'.member l' = some m' →
        ((∃ k, c.req (p ++ [.label l']) = some (.rows k)) ∨ (c.req (p ++ [.label l']) = none ∧ m'.expr = .given l' none)) →
        i.argument l' = none →
        ∃ o, M ⟨i.frame l', m'.expr⟩ = some o := by
      intro p i rs l' j D' m' ⟨q0, hq0, hpre⟩ hi hD' hm' hcond hargn
      have hiT := E.setup.instanceAt (infraFor .structural).frameOfInstance (infraFor .structural).forcesTyped hsnd hi
      have hl := E.spec.suppliedRow Φ l fb rv d ⟨d, []⟩ [] a T M E.inv E.minv q0 p i rs l' j D' m'
        hAt E.memo harg hr hq0 hpre hi hiT hD' hm' hcond hargn
      obtain ⟨o, ho, -⟩ := E.get (row_place_framed E.setup hiT hD' hm') hl.2 hl.1
      exact ⟨o, ho⟩
    have hsz : SizesDefinedOn c M Φ.instance.definition l SzD := by
      intro q j rs m' u dd e' hnu hi hsite hsize hrank
      have hiT := E.setup.instanceAt (infraFor .structural).frameOfInstance (infraFor .structural).forcesTyped hsnd hi
      have hdj := instanceAt_definition (infraFor .structural) E.setup hsnd hi dd hsite
      have hl := E.spec.suppliedSize Φ l fb rv d ⟨d, []⟩ [] a T M E.inv E.minv q j rs m' u dd e'
        hAt E.memo harg hr hnu hi hiT hsite hsize hrank hdj
      obtain ⟨D'', hD'', hszz⟩ := Option.bind_eq_some_iff.mp hsize
      obtain ⟨o, ho, hok⟩ := E.get (Or.inr ⟨m', u, j, rfl, hiT, D'', e', by rw [hdj]; exact hD'', hszz⟩) hl.2 hl.1
      exact ⟨o, ho, fun v hv => hok.2.2 j.sizeFrame m' u v rfl hv⟩
    have hPf : ∀ n' fs, rv.HasAmount n' fs → ∀ f ∈ fs, Pf f.1 ∧ SzD f.1 f.2.1 f.2.2.1 := by
      intro n' fs hh f hfm
      refine ⟨⟨f.1, ⟨n', fs, hh, List.mem_map_of_mem hfm⟩, List.prefix_refl _⟩,
        ⟨n', fs, f.2.2.2, hh, hfm⟩⟩
    obtain ⟨rr, o, hrs⟩ := readsSup_exists' E.setup hW Pf hpc SzD hApp hRow Φ Φ.instance l
      m.ty hsz (sizeOf rv + 1) rv m.ty (Nat.lt_succ_self _) hPf
    refine ⟨rr, o, hrs, ?_⟩
    intro r hr'
    obtain ⟨o', ho'⟩ := readsSup_defd hrs r hr'
    exact ⟨lower_of_some E.memo.1 ho', E.memoFr _ _ ho'⟩

theorem stepEx_given {c : Ctx} {A : Annotations} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop}
    {π : Place} {M : Memo} (E : PEnvB c A Lower Fr Inv π M) (hW : WalkRules c M) {Φ : Frame} {e : Expr}
    {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩)
    (h : At c A Φ e d Γ ns a T) (hf : Fam.given e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = .given l fb := by
    cases e <;> first | exact ⟨_, _, rfl⟩ | exact hf.elim
  have G := E.givenReads hW hπ h
  subst hπ
  exact stepG_given G

end Lemma.Ir
