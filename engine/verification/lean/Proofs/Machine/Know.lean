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

/-- The paths of the units of an amount of the table of a request. -/
def amountIds (vals : List eval.request.ReqVal) (a : Usize) : List Usize :=
  match vals[a.val]? with
  | some (.Amount _ fs) => fs.val.map (·.path)
  | _ => []

open eval.paths eval.given

abbrev knownSlot := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot KnownPath

/-- Distinct named paths have their own dense index for this value. The
fact cache outlives that index and can be shared by subsequent values. -/
structure KnownModel {M T : Type} {limit : Nat} {ops : PathBuffer M}
    (model : PathModel ops limit) (slot : plan.typing.Slot M T) : Prop where
  register : ∀ s (base : PathIndex) (keys : List Usize) path value added ix,
    model.live s → IxRep base keys → keys.length < limit →
    base.insert path 0#usize value = ok (added,ix) →
    ops.register s base path value ⦃ r => match r.1 with
      | .Err reason => model.stopped r.2.1 reason
      | .Ok yes => model.live r.2.1 ∧ yes = added ∧ r.2.2 = ix ⦄
  store : ∀ s (v : alloc.vec.Vec T) path out, model.live s →
    v.val.length < Usize.max → v.val.length < limit → v.push path = ok out →
    slot.store s v path ⦃ r => match r.1 with
      | .Err reason => model.stopped r.2.1 reason
      | .Ok _ => model.live r.2.1 ∧ r.2.2 = out ⦄

theorem directIndex (T : Type) (limit : Nat) :
    KnownModel (directPathsAt limit) (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot T) where
  register := by
    intro s base keys path value added ix _ _ _ inserted
    simp [plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer.register,inserted,uncurry,
      directPathsAt]
  store := by
    intro s v path out _ _ _ pushed
    simp [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,pushed,directPathsAt]

theorem plainKnown : KnownModel directPaths knownSlot :=
  directIndex _ _

variable {M : Type} {limit : Nat} {ops : PathBuffer M} {slot : plan.typing.Slot M KnownPath}
    {model : PathModel ops limit} {state : M}

abbrev KnownResult (M : Type) := core.result.Result Unit eval.storage.Stop × Paths × KnownPaths × M

def KnownPost (model : PathModel ops limit) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (ps : List Usize) (known : KnownPaths) (ids : List Usize)
    (direct : Result (KnownResult plan.occurrences.Direct)) (r : KnownResult M) : Prop :=
  match r.1 with
  | .Err reason => model.stopped r.2.2.2 reason
  | .Ok _ => model.live r.2.2.2 ∧ direct = ok (.Ok (),r.2.1,r.2.2.1,()) ∧
      ∃ ps', PathsInv ctx heap c r.2.1 ps' ∧ ps ⊆ ps' ∧ Knows c heap known ids r.2.2.1

/-- An index hit leaves both tables untouched. A miss first resolves
the path and then stores one entry without an instance or reads. -/
theorem know_spec (b : KnownModel model slot) (active : model.live state)
    (E : PEnv nodes ctx heap c) {paths : Paths} {ps : List Usize}
    (I : PathsInv ctx heap c paths ps) {known : KnownPaths} {qs : List Usize}
    (B : KnownBase c heap known qs) (hroom : heap.cells.val.length < Usize.max)
    (bound : heap.cells.val.length < limit) (path : Usize) (key : Key)
    (hp : PathRep heap path.val key) :
    eval.paths.Paths.know ops slot paths ctx heap known path state ⦃ r =>
      KnownPost model ctx heap c ps known [path]
        (eval.paths.Paths.know plainPaths knownSlot paths ctx heap known path ()) r ⦄ := by
  have few := B.length_le
  have len := B.len
  have input : ∃ yes ix, known.index.insert path 0#usize known.paths.len = ok (yes,ix) := by
    by_cases mem : path ∈ qs
    · obtain ⟨⟨yes,ix⟩,call,_⟩ := spec_imp_exists (ix_insert_held B.ix path known.paths.len mem)
      exact ⟨yes,ix,call⟩
    obtain ⟨⟨yes,ix⟩,call,_⟩ := spec_imp_exists (ix_insert B.ix path known.paths.len mem
      (by omega) (by rw [alloc.vec.Vec.len_val]; exact len))
    exact ⟨yes,ix,call⟩
  obtain ⟨yes,ix,input⟩ := input
  obtain ⟨⟨result,next,idx⟩,call,post⟩ := spec_imp_exists
    (b.register state _ _ _ _ _ _ active B.ix (few.trans_lt bound) input)
  unfold eval.paths.Paths.know
  cases result with
  | Err reason =>
    simpa [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,KnownPost] using post
  | Ok added =>
  obtain ⟨alive,hy,hix⟩ := post
  change idx = ix at hix
  subst added idx
  cases yes
  case false =>
    obtain ⟨⟨f,p1⟩,_,hf,_⟩ := spec_imp_exists (at_spec E I path key hp)
    simp only [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      Bool.false_eq_true,ite_false,spec_ok,KnownPost]
    refine ⟨alive,?_,ps,I,fun _ h => h,.cons hp hf ?_ .nil⟩
    · simp [plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer.register,input,uncurry]
    · simp [knowStep,input,uncurry]
  obtain ⟨⟨result,cache,t⟩,read,post⟩ := spec_imp_exists
    (read_path_spec model bound.le alive E I path key hp)
  cases result with
  | Err reason =>
    simpa [call,read,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,KnownPost] using post
  | Ok f =>
  obtain ⟨valid,raw,hf,ps',I',sub,_⟩ := post
  let entry : KnownPath :=
    { path, site := if f.zero then none else f.site,
      «class» := f.class, «instance» := none, reads := alloc.vec.Vec.new _ }
  obtain ⟨v,push,_⟩ := spec_imp_exists
    (alloc.vec.Vec.push_spec known.paths entry (by scalar_tac))
  obtain ⟨⟨decision,u,out⟩,save,post⟩ := spec_imp_exists
    (b.store t known.paths entry v valid (by omega) (by omega) push)
  have changeKnown : knowStep known path f = ok ⟨ix,v⟩ := by
    cases z : f.zero <;> simp [entry,z] at push <;> simp [knowStep,input,z,push,uncurry]
  cases decision with
  | Err reason =>
    cases z : f.zero <;> simp only [entry,z,ite_true,Bool.false_eq_true,ite_false] at save <;>
      simpa [call,read,save,z,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,KnownPost] using post
  | Ok =>
    obtain ⟨valid',heq⟩ := post
    change out = v at heq
    subst out
    have result : KnownPost model ctx heap c ps known [path]
        (Paths.know plainPaths knownSlot paths ctx heap known path ())
        (.Ok (),cache,⟨ix,v⟩,u) := by
      refine ⟨valid',?_,ps',I',sub,.cons hp hf changeKnown .nil⟩
      cases z : f.zero <;> simp [entry,z] at push <;>
        simp [Paths.know,plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer.register,
          input,raw,z,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
          push,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    unfold Paths.know at result
    cases z : f.zero <;> simp [entry,z] at save <;>
      simpa only [call,read,save,z,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        ite_true,Bool.false_eq_true,ite_false,spec_ok] using result

/-- Both loops walk a slice in order. A failure returns both partial
tables. On success each prefix exactly reproduces the direct loop. -/
abbrev scanNamed {α T : Type} (xs : Slice α)
    (visit : Paths → KnownPaths → α → T → Result (KnownResult T))
    (p : Paths) (kn : KnownPaths) (s : T) (atIndex : Usize) :=
  loop (fun (cache,known,host,i) => do
    if i < xs.len then
      let x ← Slice.index_usize xs i
      let (r,out,more,next) ← visit cache known x host
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ =>
        let j ← i + 1#usize
        ok (cont (out,more,next,j))
      | .Break residual =>
        let result ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame eval.storage.Stop) residual
        ok (done (result,out,more,next))
    else ok (done (core.result.Result.Ok (),cache,known,host))) (p,kn,s,atIndex)

theorem scan_named {α β : Type} {xs : Slice α} {ys : List β} {rel : α → β → Prop}
    (ids : α → List Usize)
    (visit : Paths → KnownPaths → α → M → Result (KnownResult M))
    (direct : Paths → KnownPaths → α → plan.occurrences.Direct →
      Result (KnownResult plan.occurrences.Direct))
    {paths : Paths} {ps : List Usize} {known : KnownPaths} {qs : List Usize}
    (active : model.live state) (I : PathsInv ctx heap c paths ps)
    (B : KnownBase c heap known qs) (hroom : heap.cells.val.length < Usize.max)
    (input : List.Forall₂ rel xs.val ys)
    (one : ∀ {p kn s ps' qs' x y}, model.live s → PathsInv ctx heap c p ps' →
      KnownBase c heap kn qs' → rel x y →
      visit p kn x s ⦃ r => KnownPost model ctx heap c ps' kn (ids x) (direct p kn x ()) r ⦄) :
    scanNamed xs visit paths known state 0#usize ⦃ r =>
      KnownPost model ctx heap c ps known (xs.val.flatMap ids)
        (scanNamed xs direct paths known () 0#usize) r ⦄ := by
  let start := scanNamed xs direct paths known () 0#usize
  apply loop.spec_decr_nat
    (measure := fun (q : Paths × KnownPaths × M × Usize) => xs.val.length - q.2.2.2.val)
    (inv := fun q => model.live q.2.2.1 ∧ q.2.2.2.val ≤ xs.val.length ∧
      start = scanNamed xs direct q.1 q.2.1 () q.2.2.2 ∧
      ∃ ps', PathsInv ctx heap c q.1 ps' ∧ ps ⊆ ps' ∧
      Knows c heap known ((xs.val.take q.2.2.2.val).flatMap ids) q.2.1)
  · rintro ⟨cache,items,s,i⟩ ⟨alive,le,run,ps',I',sub,hk⟩
    simp only at le run I' hk ⊢
    by_cases inside : i < xs.len
    case neg =>
      have hie : i.val = xs.val.length := by
        have lo : xs.val.length ≤ i.val := by simpa using inside
        omega
      rw [hie,List.take_length] at hk
      simp only [inside,ite_false,spec_ok,KnownPost]
      refine ⟨alive,?_,ps',I',sub,hk⟩
      change start = _
      rw [run,scanNamed,Cursor.cursor_loop_eq]
      simp only [inside,ite_false,bind_ok]
    have lt : i.val < xs.val.length := by simpa using inside
    have yl : i.val < ys.length := by rw [← List.Forall₂.length_eq input]; exact lt
    have hx : rel xs.val[i.val] ys[i.val] := by
      have := given_forall₂_getElem? input i.val
      simpa only [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem yl] using this
    have get : Slice.index_usize xs i = ok xs.val[i.val] :=
      HeapSpec.slice_index_ok (List.getElem?_eq_getElem lt)
    obtain ⟨qs',B',_⟩ := hk.base hroom B
    obtain ⟨⟨decision,out,more,t⟩,call,post⟩ := spec_imp_exists (one alive I' B' hx)
    cases decision with
    | Err reason =>
      simpa [inside,get,call,uncurry,KnownPost,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] using post
    | Ok =>
    obtain ⟨next,plain,ps1,I1,sub1,hw⟩ := post
    obtain ⟨j,inc,eq⟩ := spec_imp_exists
      (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp only [inside,ite_true,get,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      inc,spec_ok]
    have hj : j.val = i.val + 1 := by scalar_tac
    refine ⟨⟨next,by omega,?_,ps1,I1,fun _ h => sub1 (sub h),?_⟩,by omega⟩
    · rw [run]
      conv => lhs; rw [scanNamed,Cursor.cursor_loop_eq]
      simp only [inside,ite_true,get,plain,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
      rfl
    · rw [hj,flatMap_take_succ _ _ lt]
      exact hk.append hw
  · exact ⟨active,by simp,rfl,ps,I,fun _ h => h,by simpa using Knows.nil⟩

theorem know_amount_spec (b : KnownModel model slot) (active : model.live state)
    (E : PEnv nodes ctx heap c) {paths : Paths} {ps : List Usize}
    (I : PathsInv ctx heap c paths ps) {known : KnownPaths} {qs : List Usize}
    (B : KnownBase c heap known qs) (hroom : heap.cells.val.length < Usize.max)
    (bound : heap.cells.val.length < limit) (a : Usize) (y : ReqVal)
    (ha : AmRep ctx.request.values.val heap a y) :
    Paths.know_amount ops slot paths ctx heap known a state ⦃ r =>
      KnownPost model ctx heap c ps known (amountIds ctx.request.values.val a)
        (Paths.know_amount plainPaths knownSlot paths ctx heap known a ()) r ⦄ := by
  obtain ⟨hrep,n,fs,rfl⟩ := ha
  cases hrep with
  | amount h hv hq hf =>
    rename_i q fv
    simp only [Paths.know_amount,scan_vec_index_ok _ _ _ h,bind_ok,amountIds,h]
    have reps : List.Forall₂ (ReqFactorRep heap) (alloc.vec.Vec.deref fv).val fs := by
      simpa [alloc.vec.Vec.deref] using hf
    have result := scan_named (fun f : eval.request.ReqFactor => [f.path])
      (fun p kn f s => Paths.know ops slot p ctx heap kn f.path s)
      (fun p kn f s => Paths.know plainPaths knownSlot p ctx heap kn f.path s)
      active I B hroom reps (fun alive ip base rep => know_spec b alive E ip base hroom bound _ _ rep.1)
    have same : (alloc.vec.Vec.deref fv).val.flatMap (fun f => [f.path]) =
        fv.val.map (·.path) := by
      have single (xs : List eval.request.ReqFactor) :
          xs.flatMap (fun f => [f.path]) = xs.map (·.path) := by
        induction xs with
        | nil => rfl
        | cons a xs ih => simp [ih]
      simpa [alloc.vec.Vec.deref] using single fv.val
    rw [same] at result
    exact result

theorem try_know_amounts_spec (b : KnownModel model slot) (active : model.live state)
    (E : PEnv nodes ctx heap c) {paths : Paths} {ps : List Usize}
    (I : PathsInv ctx heap c paths ps) {known : KnownPaths} {qs : List Usize}
    (B : KnownBase c heap known qs) (hroom : heap.cells.val.length < Usize.max)
    (bound : heap.cells.val.length < limit) (am : alloc.vec.Vec Usize) (ys : List ReqVal)
    (ham : List.Forall₂ (AmRep ctx.request.values.val heap) am.val ys) :
    Paths.try_know_amounts ops slot paths ctx heap known (alloc.vec.Vec.deref am) state ⦃ r =>
      KnownPost model ctx heap c ps known (am.val.flatMap (amountIds ctx.request.values.val))
        (Paths.try_know_amounts plainPaths knownSlot paths ctx heap known (alloc.vec.Vec.deref am) ()) r ⦄ := by
  have reps : List.Forall₂ (AmRep ctx.request.values.val heap) (alloc.vec.Vec.deref am).val ys := by
    simpa [alloc.vec.Vec.deref] using ham
  have result := scan_named (amountIds ctx.request.values.val)
    (fun p kn a s => Paths.know_amount ops slot p ctx heap kn a s)
    (fun p kn a s => Paths.know_amount plainPaths knownSlot p ctx heap kn a s)
    active I B hroom reps (fun alive ip base rep => know_amount_spec b alive E ip base hroom bound _ _ rep)
  rw [show (alloc.vec.Vec.deref am).val = am.val by simp [alloc.vec.Vec.deref]] at result
  exact result

/-- The direct caller cannot refuse a reservation. The same ordered
sequence of known paths is used in evaluation and both query worlds. -/
theorem know_amounts_loop_spec (E : PEnv nodes ctx heap c) {paths : Paths}
    {ps : List Usize} (I : PathsInv ctx heap c paths ps) {known : KnownPaths}
    {qs : List Usize} (B : KnownBase c heap known qs)
    (hroom : heap.cells.val.length < Usize.max) (am : alloc.vec.Vec Usize) (ys : List ReqVal)
    (ham : List.Forall₂ (AmRep ctx.request.values.val heap) am.val ys) :
    paths.know_amounts ctx heap known (alloc.vec.Vec.deref am) ⦃ r => ∃ ps',
      PathsInv ctx heap c r.1 ps' ∧ ps ⊆ ps' ∧
      Knows c heap known (am.val.flatMap (amountIds ctx.request.values.val)) r.2 ⦄ := by
  unfold Paths.know_amounts
  refine spec_bind (try_know_amounts_spec plainKnown (state := ()) trivial E I B hroom hroom am ys ham) ?_
  rintro ⟨decision,cache,out,s⟩ post
  cases decision with
  | Err => exact False.elim post
  | Ok => exact (spec_ok _).mpr post.2.2

end Lemma.Machine
