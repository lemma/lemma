module
public import Proofs.Paths.Mono
public import Proofs.Machine.Amounts

/-! `Paths::know_value`: what is known of the paths that a supplied value names, before the
instances on them are found. `Knows` says how it is built, one path at a time from the facts of the
path; the facts of a path are the same whenever they are made, so what is known of the paths of a
value is the same whenever it is made (`Knows.det`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Link.PathsSpec

/-- One path added to what is known, with its facts (`Paths::know`). -/
def knowStep (known : eval.given.KnownPaths) (path : Usize) (f : eval.paths.PathFacts) :
    Result eval.given.KnownPaths := do
  let (b, pi) ← eval.paths.PathIndex.insert known.index path 0#usize
    (alloc.vec.Vec.len known.paths)
  if b then
    if f.zero then
      let v ← alloc.vec.Vec.push known.paths
        ({ path, site := none, «class» := f.class, «instance» := none,
           reads := alloc.vec.Vec.new eval.outcome.Place } : eval.given.KnownPath)
      ok { index := pi, paths := v }
    else
      let v ← alloc.vec.Vec.push known.paths
        ({ path, site := f.site, «class» := f.class, «instance» := none,
           reads := alloc.vec.Vec.new eval.outcome.Place } : eval.given.KnownPath)
      ok { index := pi, paths := v }
  else ok { known with index := pi }

/-- What is known after the paths `ps` are added, each with its facts. -/
inductive Knows (c : Ctx) (heap : eval.heap.Heap) :
    eval.given.KnownPaths → List Usize → eval.given.KnownPaths → Prop where
  | nil {kn : eval.given.KnownPaths} : Knows c heap kn [] kn
  | cons {kn kn1 kn2 : eval.given.KnownPaths} {p : Usize} {ps : List Usize} {key : Key}
      {f : eval.paths.PathFacts} (hp : PathRep heap p.val key) (hf : FactsRep c heap f key)
      (hs : knowStep kn p f = ok kn1) (hr : Knows c heap kn1 ps kn2) :
      Knows c heap kn (p :: ps) kn2

theorem Knows.append {c : Ctx} {heap : eval.heap.Heap} {kn kn1 kn2 : eval.given.KnownPaths}
    {ps qs : List Usize} (h : Knows c heap kn ps kn1) (h' : Knows c heap kn1 qs kn2) :
    Knows c heap kn (ps ++ qs) kn2 := by
  induction h with
  | nil => exact h'
  | cons hp hf hs _ ih => exact .cons hp hf hs (ih h')

theorem Knows.mono {c : Ctx} {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap')
    {kn kn1 : eval.given.KnownPaths} {ps : List Usize} (h : Knows c heap kn ps kn1) :
    Knows c heap' kn ps kn1 := by
  induction h with
  | nil => exact .nil
  | cons hp hf hs _ ih => exact .cons (Lemma.Link.HeapSpec.pathRep_mono he hp) (hf.mono he) hs ih

/-- What is known of the paths of a value is the same whenever it is made. -/
theorem Knows.det {nodes : List ir.program.Node} {c : Ctx} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {kn a b : eval.given.KnownPaths} {ps : List Usize}
    (h : Knows c heap kn ps a) (h' : Knows c heap kn ps b) : a = b := by
  induction h with
  | nil => cases h'; rfl
  | cons hp hf hs _ ih =>
    cases h' with
    | cons hp' hf' hs' hr' =>
      obtain rfl := Lists.pathFun hp _ hp'
      obtain rfl := FactsRep.unique hw hf hf'
      rw [hs] at hs'
      simp only [ok.injEq] at hs'
      subst hs'
      exact ih hr'

/-- What is known of paths before the instances on them are found: the paths `qs`, each with its
class and the definition of its site, no instance and no place read. -/
structure KnownBase (c : Ctx) (heap : eval.heap.Heap) (kn : eval.given.KnownPaths)
    (qs : List Usize) : Prop where
  ix : IxRep kn.index qs
  len : kn.paths.val.length = qs.length
  ent : ∀ (i : Nat) (q : Usize) (kp : eval.given.KnownPath), qs[i]? = some q →
    kn.paths.val[i]? = some kp → kp.path = q ∧ kp.instance = none ∧
      kp.reads = alloc.vec.Vec.new eval.outcome.Place ∧
      ∃ key f, PathRep heap q.val key ∧ FactsRep c heap f key ∧ kp.class = f.class ∧
        kp.site = (if f.zero then none else f.site)

theorem KnownBase.rep {c : Ctx} {heap : eval.heap.Heap} {kn : eval.given.KnownPaths}
    {qs : List Usize} (B : KnownBase c heap kn qs) {q : Usize} (hq : q ∈ qs) :
    ∃ key, PathRep heap q.val key := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
  have hlt : i < kn.paths.val.length := by
    rw [B.len]; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨-, -, -, key, f, hk, -⟩ := B.ent i q _ hi (List.getElem?_eq_getElem hlt)
  exact ⟨key, hk⟩

theorem KnownBase.length_le {c : Ctx} {heap : eval.heap.Heap} {kn : eval.given.KnownPaths}
    {qs : List Usize} (B : KnownBase c heap kn qs) : qs.length ≤ heap.cells.val.length :=
  held_length_le B.ix.nodup fun q hq => by
    obtain ⟨key, hk⟩ := B.rep hq
    exact Lemma.Link.PathRep.lt hk

theorem KnownBase.new {c : Ctx} {heap : eval.heap.Heap} :
    ∃ kn, eval.given.KnownPaths.new = ok kn ∧ KnownBase c heap kn [] := by
  obtain ⟨ix, hix, hrep⟩ := spec_imp_exists ix_new
  refine ⟨{ index := ix, paths := alloc.vec.Vec.new _ }, ?_, hrep, rfl, ?_⟩
  · unfold eval.given.KnownPaths.new
    rw [hix]
    simp
  · intro i q kp hq
    simp at hq

/-- A path added keeps what is known in order. -/
theorem knowStep_base {c : Ctx} {heap : eval.heap.Heap} {kn kn1 : eval.given.KnownPaths}
    {qs : List Usize} (B : KnownBase c heap kn qs) {p : Usize} {key : Key}
    {f : eval.paths.PathFacts} (hp : PathRep heap p.val key) (hf : FactsRep c heap f key)
    (hroom : heap.cells.val.length < Usize.max) (hs : knowStep kn p f = ok kn1) :
    ∃ qs', KnownBase c heap kn1 qs' ∧ qs ⊆ qs' ∧ p ∈ qs' ∧ ∀ q ∈ qs', q ∈ qs ∨ q = p := by
  have hlen := B.length_le
  unfold knowStep at hs
  by_cases hmem : p ∈ qs
  · obtain ⟨⟨b, pi⟩, hins, hb, hpi⟩ := spec_imp_exists
      (ix_insert_held B.ix p (alloc.vec.Vec.len kn.paths) hmem)
    simp only at hb hpi
    subst hb hpi
    rw [hins] at hs
    simp at hs
    subst hs
    exact ⟨qs, B, fun x hx => hx, hmem, fun q hq => .inl hq⟩
  · obtain ⟨⟨b, pi⟩, hins, hb, hpi⟩ := spec_imp_exists
      (ix_insert B.ix p (alloc.vec.Vec.len kn.paths) hmem (by omega)
        (by rw [alloc.vec.Vec.len_val]; exact B.len))
    simp only at hb hpi
    subst hb
    rw [hins] at hs
    simp only [bind_ok] at hs
    have fin : ∀ (kp : eval.given.KnownPath) (v : alloc.vec.Vec eval.given.KnownPath),
        v.val = kn.paths.val ++ [kp] → kp.path = p → kp.instance = none →
        kp.reads = alloc.vec.Vec.new eval.outcome.Place → kp.class = f.class →
        kp.site = (if f.zero then none else f.site) →
        ∃ qs', KnownBase c heap ({ index := pi, paths := v } : eval.given.KnownPaths) qs' ∧
          qs ⊆ qs' ∧ p ∈ qs' ∧ ∀ q ∈ qs', q ∈ qs ∨ q = p := by
      intro kp v hv h1 h2 h3 h4 h5
      refine ⟨qs ++ [p], ⟨hpi, by simp [hv, B.len], ?_⟩, by simp, by simp, by simp⟩
      intro i q kp' hq hkp
      simp only at hkp
      rw [hv] at hkp
      by_cases hi : i < qs.length
      · rw [List.getElem?_append_left hi] at hq
        rw [List.getElem?_append_left (by rw [B.len]; exact hi)] at hkp
        exact B.ent i q kp' hq hkp
      · have hie : i = qs.length := by
          have := (List.getElem?_eq_some_iff.mp hq).1
          simp at this
          omega
        subst hie
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hq
        rw [← B.len] at hkp
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hkp
        subst hq hkp
        exact ⟨h1, h2, h3, key, f, hp, hf, h4, h5⟩
    cases hz : f.zero with
    | true =>
      simp only [hz, ite_true] at hs
      obtain ⟨v, he, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec kn.paths
        ({ path := p, site := none, «class» := f.class, «instance» := none,
           reads := alloc.vec.Vec.new eval.outcome.Place } : eval.given.KnownPath)
        (by have := B.len; scalar_tac))
      rw [he] at hs
      simp at hs
      subst hs
      exact fin _ v hv rfl rfl rfl rfl (by simp [hz])
    | false =>
      simp only [hz, Bool.false_eq_true, ite_false] at hs
      obtain ⟨v, he, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec kn.paths
        ({ path := p, site := f.site, «class» := f.class, «instance» := none,
           reads := alloc.vec.Vec.new eval.outcome.Place } : eval.given.KnownPath)
        (by have := B.len; scalar_tac))
      rw [he] at hs
      simp at hs
      subst hs
      exact fin _ v hv rfl rfl rfl rfl (by simp [hz])

theorem Knows.base {c : Ctx} {heap : eval.heap.Heap} (hroom : heap.cells.val.length < Usize.max)
    {kn kn1 : eval.given.KnownPaths} {ps : List Usize} (h : Knows c heap kn ps kn1) :
    ∀ {qs : List Usize}, KnownBase c heap kn qs →
      ∃ qs', KnownBase c heap kn1 qs' ∧ qs ⊆ qs' ∧ (∀ p ∈ ps, p ∈ qs') ∧
        ∀ q ∈ qs', q ∈ qs ∨ q ∈ ps := by
  induction h with
  | nil => intro qs B; exact ⟨qs, B, fun x hx => hx, by simp, fun q hq => .inl hq⟩
  | cons hp hf hs _ ih =>
    intro qs B
    obtain ⟨q1, B1, hsub1, hmem1, hof1⟩ := knowStep_base B hp hf hroom hs
    obtain ⟨q2, B2, hsub2, hmem2, hof2⟩ := ih B1
    refine ⟨q2, B2, fun x hx => hsub2 (hsub1 hx), ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hsub2 hmem1
      · exact hmem2 p hp
    · intro q hq
      rcases hof2 q hq with h | h
      · rcases hof1 q h with h | rfl
        · exact .inl h
        · exact .inr List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ h)

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
  {c : Ctx}

/-- `Paths::know`: a path is added to what is known, with its facts. -/
theorem know_spec (E : PEnv nodes ctx heap c) {paths : eval.paths.Paths} {ps : List Usize}
    (I : PathsInv ctx heap c paths ps) {known : eval.given.KnownPaths} {qs : List Usize}
    (B : KnownBase c heap known qs) (hroom : heap.cells.val.length < Usize.max)
    (path : Usize) (key : Key) (hp : PathRep heap path.val key) :
    eval.paths.Paths.know paths ctx heap known path ⦃ r => ∃ ps' f,
      PathsInv ctx heap c r.1 ps' ∧ ps ⊆ ps' ∧ FactsRep c heap f key ∧
      knowStep known path f = ok r.2 ⦄ := by
  have hlen := B.length_le
  unfold eval.paths.Paths.know
  by_cases hmem : path ∈ qs
  · obtain ⟨⟨b, pi⟩, hins, hb, hpi⟩ := spec_imp_exists
      (ix_insert_held B.ix path (alloc.vec.Vec.len known.paths) hmem)
    simp only at hb hpi
    subst hb hpi
    obtain ⟨⟨f, p1⟩, -, hf, -⟩ := spec_imp_exists (at_spec E I path key hp)
    dsimp only
    rw [hins]
    simp only [bind_ok]
    show (ok (paths, _)) ⦃ _ ⦄
    simp only [spec_ok]
    refine ⟨ps, f, I, fun x hx => hx, hf, ?_⟩
    unfold knowStep
    rw [hins]
    simp
  · obtain ⟨⟨b, pi⟩, hins, hb, hpi⟩ := spec_imp_exists
      (ix_insert B.ix path (alloc.vec.Vec.len known.paths) hmem (by omega)
        (by rw [alloc.vec.Vec.len_val]; exact B.len))
    simp only at hb hpi
    subst hb
    dsimp only
    rw [hins]
    simp only [bind_ok]
    show (Aeneas.Std.bind _ _) ⦃ _ ⦄
    refine spec_bind (at_spec E I path key hp) ?_
    rintro ⟨f, p1⟩ ⟨hf, ps', I', hsub, -⟩
    simp only at hf I'
    show (if f.zero = true then _ else _) ⦃ _ ⦄
    have step : knowStep known path f = (do
        if f.zero then
          let v ← alloc.vec.Vec.push known.paths
            ({ path, site := none, «class» := f.class, «instance» := none,
               reads := alloc.vec.Vec.new eval.outcome.Place } : eval.given.KnownPath)
          ok { index := pi, paths := v }
        else
          let v ← alloc.vec.Vec.push known.paths
            ({ path, site := f.site, «class» := f.class, «instance» := none,
               reads := alloc.vec.Vec.new eval.outcome.Place } : eval.given.KnownPath)
          ok { index := pi, paths := v }) := by
      unfold knowStep
      rw [hins]
      simp
    cases hz : f.zero with
    | true =>
      simp only [hz, ite_true] at step ⊢
      obtain ⟨v, he, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec known.paths
        ({ path, site := none, «class» := f.class, «instance» := none,
           reads := alloc.vec.Vec.new eval.outcome.Place } : eval.given.KnownPath)
        (by have := B.len; scalar_tac))
      rw [he] at step ⊢
      simp only [bind_ok] at step
      simp only [bind_ok, spec_ok]
      exact ⟨ps', f, I', hsub, hf, step⟩
    | false =>
      simp only [hz, Bool.false_eq_true, ite_false] at step ⊢
      obtain ⟨v, he, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec known.paths
        ({ path, site := f.site, «class» := f.class, «instance» := none,
           reads := alloc.vec.Vec.new eval.outcome.Place } : eval.given.KnownPath)
        (by have := B.len; scalar_tac))
      rw [he] at step ⊢
      simp only [bind_ok] at step
      simp only [bind_ok, spec_ok]
      exact ⟨ps', f, I', hsub, hf, step⟩

/-- The paths of the units of an amount of the table of a request. -/
def amountIds (vals : List eval.request.ReqVal) (a : Usize) : List Usize :=
  match vals[a.val]? with
  | some (.Amount _ fs) => fs.val.map (·.path)
  | _ => []

/-- `Paths::know_amount`: the paths of the units of an amount are added to what is known. -/
theorem know_amount_spec (E : PEnv nodes ctx heap c) {paths : eval.paths.Paths}
    {ps : List Usize} (I : PathsInv ctx heap c paths ps) {known : eval.given.KnownPaths}
    {qs : List Usize} (B : KnownBase c heap known qs)
    (hroom : heap.cells.val.length < Usize.max) (a : Usize) (y : ReqVal)
    (ha : AmRep ctx.request.values.val heap a y) :
    eval.paths.Paths.know_amount paths ctx heap known a ⦃ r => ∃ ps',
      PathsInv ctx heap c r.1 ps' ∧ ps ⊆ ps' ∧
      Knows c heap known (amountIds ctx.request.values.val a) r.2 ⦄ := by
  obtain ⟨hrep, n, fs, rfl⟩ := ha
  unfold eval.paths.Paths.know_amount
  cases hrep with
  | amount h hv hq hf =>
    rename_i q fv
    rw [scan_vec_index_ok _ _ _ h]
    simp only [bind_ok]
    have hids : amountIds ctx.request.values.val a = fv.val.map (·.path) := by
      simp [amountIds, h]
    rw [hids]
    have hctx : eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables
        (eval.request.Request.mk ctx.request.values ctx.request.entries ctx.request.first) =
        ctx := rfl
    unfold eval.paths.Paths.know_amount_loop
    apply loop.spec_decr_nat
      (measure := fun (q : eval.paths.Paths × eval.given.KnownPaths × Usize) =>
        fv.val.length - q.2.2.val)
      (inv := fun q => q.2.2.val ≤ fv.val.length ∧ ∃ ps', PathsInv ctx heap c q.1 ps' ∧
        ps ⊆ ps' ∧ Knows c heap known ((fv.val.take q.2.2.val).map (·.path)) q.2.1)
    · rintro ⟨self, kn, i⟩ ⟨hi, ps', I', hsub, hk⟩
      simp only at hi I' hk ⊢
      unfold eval.paths.Paths.know_amount_loop.body
      by_cases hlt : i < alloc.vec.Vec.len fv
      · have hil : i.val < fv.val.length := by simpa using hlt
        simp only [hlt, ite_true, hctx]
        have hidx : fv.val[i.val]? = some fv.val[i.val] := List.getElem?_eq_getElem hil
        rw [scan_vec_index_ok _ _ _ hidx]
        simp only [bind_ok]
        have hfi : i.val < fs.length := by rw [← List.Forall₂.length_eq hf]; exact hil
        have hR : ReqFactorRep heap fv.val[i.val] fs[i.val] := by
          have := given_forall₂_getElem? hf i.val
          simp only [hidx, List.getElem?_eq_getElem hfi] at this
          exact this
        obtain ⟨qs1, B1, -, -⟩ := hk.base hroom B
        refine spec_bind (know_spec E I' B1 hroom _ _ hR.1) ?_
        rintro ⟨self1, kn1⟩ ⟨ps1, f, I1, hsub1, hf1, hs1⟩
        simp only at I1 hs1 ⊢
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ⟨ps1, I1, fun x hx => hsub1 (hsub hx), ?_⟩, by omega⟩
        rw [hi1, List.take_succ_eq_append_getElem hil, List.map_append]
        exact hk.append (.cons hR.1 hf1 hs1 .nil)
      · simp only [hlt, ite_false, spec_ok]
        have hil : fv.val.length ≤ i.val := by simpa using hlt
        have hie : i.val = fv.val.length := by omega
        rw [hie, List.take_length] at hk
        exact ⟨ps', I', hsub, hk⟩
    · exact ⟨by simp, ps, I, fun x hx => hx, by simpa using Knows.nil⟩

/-- `Paths::know_value`: the paths of the amounts of a value are added to what is known. -/
theorem know_value_loop_spec (E : PEnv nodes ctx heap c) {paths : eval.paths.Paths}
    {ps : List Usize} (I : PathsInv ctx heap c paths ps) {known : eval.given.KnownPaths}
    {qs : List Usize} (B : KnownBase c heap known qs)
    (hroom : heap.cells.val.length < Usize.max) (am : alloc.vec.Vec Usize) (ys : List ReqVal)
    (ham : List.Forall₂ (AmRep ctx.request.values.val heap) am.val ys) :
    eval.paths.Paths.know_value_loop paths ctx.program ctx.annotations ctx.tables ctx.request
      heap known am 0#usize ⦃ r => ∃ ps',
      PathsInv ctx heap c r.1 ps' ∧ ps ⊆ ps' ∧
      Knows c heap known (am.val.flatMap (amountIds ctx.request.values.val)) r.2 ⦄ := by
  have hctx : eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables ctx.request = ctx :=
    rfl
  unfold eval.paths.Paths.know_value_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.paths.Paths × eval.given.KnownPaths × Usize) =>
      am.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ am.val.length ∧ ∃ ps', PathsInv ctx heap c q.1 ps' ∧
      ps ⊆ ps' ∧ Knows c heap known
        ((am.val.take q.2.2.val).flatMap (amountIds ctx.request.values.val)) q.2.1)
  · rintro ⟨self, kn, i⟩ ⟨hi, ps', I', hsub, hk⟩
    simp only at hi I' hk ⊢
    unfold eval.paths.Paths.know_value_loop.body
    by_cases hlt : i < alloc.vec.Vec.len am
    · have hil : i.val < am.val.length := by simpa using hlt
      simp only [hlt, ite_true, hctx]
      have hidx : am.val[i.val]? = some am.val[i.val] := List.getElem?_eq_getElem hil
      rw [scan_vec_index_ok _ _ _ hidx]
      simp only [bind_ok]
      have hyi : i.val < ys.length := by rw [← List.Forall₂.length_eq ham]; exact hil
      have hR : AmRep ctx.request.values.val heap am.val[i.val] ys[i.val] := by
        have := given_forall₂_getElem? ham i.val
        simp only [hidx, List.getElem?_eq_getElem hyi] at this
        exact this
      obtain ⟨qs1, B1, -, -⟩ := hk.base hroom B
      refine spec_bind (know_amount_spec E I' B1 hroom _ _ hR) ?_
      rintro ⟨self1, kn1⟩ ⟨ps1, I1, hsub1, hk1⟩
      simp only at I1 hk1 ⊢
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ⟨ps1, I1, fun x hx => hsub1 (hsub hx), ?_⟩, by omega⟩
      rw [hi1, flatMap_take_succ _ _ hil]
      exact hk.append hk1
    · simp only [hlt, ite_false, spec_ok]
      have hil : am.val.length ≤ i.val := by simpa using hlt
      have hie : i.val = am.val.length := by omega
      rw [hie, List.take_length] at hk
      exact ⟨ps', I', hsub, hk⟩
  · exact ⟨by simp, ps, I, fun x hx => hx, by simpa using Knows.nil⟩

end Lemma.Machine
