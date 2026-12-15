module

public import Proofs.Query.RustLists2Choice
public import Proofs.Query.RustLists1Elem
public import Proofs.Query.RustRecord
public import Proofs.Machine.History

/-! Part C8 of goal 5, run 5: **`element_keys`** of `astep/lists.rs`, one element of the list of
`unique` or `index`.

- `KR.addAll`: `choice_of` over the instance values of an element, in order (`choices_loop_spec`,
  the loops `element_keys_loop0`/`loop1`, which stop at the first `Err`).
- `KR.elem`: what `element_keys` adds for an element (`ready`: its value; `pending`: its place read,
  the instances of its set, and its flags), `element_keys_spec`.
- `ChoiceErr`: the error of a choice, the first key place not given after places given with sets
  that are not empty. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists
open Lemma.Link.QueryWorld (branch_ok' branch_err' from_residual_err')

/-! ## The model -/

/-- `choice_of` over values, in order. -/
def KR.addAll (P : Program) (R : Place → ARep) (S : KR) (us : List Value) : KR :=
  us.foldl (KR.add P R) S

/-- **What `element_keys` adds** for an element `t`: its start in the pool, for a pending thunk its
place read and the flags of its set, the choices of its instance values, and whether it may be a
violation or has a choice (`every`). -/
def KR.elem (P : Program) (R : Place → ARep) (S : KR) : Thunk → KR
  | .ready u =>
    let S2 := ({ S with starts := S.starts ++ [S.pool.length] } : KR).addAll P R [u]
    { S2 with every := S2.every && decide (S.pool.length < S2.pool.length) }
  | .pending e Ψ =>
    let a := R ⟨Ψ, e⟩
    let S2 := ({ S with reads := S.reads ++ [⟨Ψ, e⟩], top := S.top || (a.mayViolation && a.isTop),
                        starts := S.starts ++ [S.pool.length] } : KR).addAll P R
      (a.parts.insts.map .inst)
    { S2 with viol := S2.viol || a.mayViolation,
              every := S2.every && (a.mayViolation || decide (S.pool.length < S2.pool.length)) }

/-- The values `element_keys` makes choices of, for an element. -/
def elemVals (R : Place → ARep) : Thunk → List Value
  | .ready u => [u]
  | .pending e Ψ => (R ⟨Ψ, e⟩).parts.insts.map .inst

/-- **The error of a choice**: `u` is an instance whose key places are `ps`, `q` stands for the
key place at `d`, not given, and every one before it is given with a set that is not empty. -/
def ChoiceErr (nodes : List ir.program.Node) (heap : eval.heap.Heap) (gv : List Place)
    (R : Place → ARec) (P : Program) (u : Value) (q : eval.outcome.Place) : Prop :=
  ∃ j ps d σ, u = .inst j ∧ keyPlaces P j = some ps ∧ ps[d]? = some σ ∧ PlaceRep nodes heap q σ ∧
    σ ∉ gv ∧ ∀ σ' ∈ ps.take d, σ' ∈ gv ∧ (R σ').rep.isEmptyB = false

theorem choiceErr_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hx : HeapExtends heap heap') {gv : List Place} {R : Place → ARec} {P : Program} {u : Value}
    {q : eval.outcome.Place} (h : ChoiceErr nodes heap gv R P u q) : ChoiceErr nodes heap' gv R P u q := by
  obtain ⟨j, ps, d, σ, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨j, ps, d, σ, h1, h2, h3, placeRep_mono (nodesMono_refl _) hx h4, h5, h6⟩

/-! ## Lengths -/

theorem add_reads_le (P : Program) (R : Place → ARep) (S : KR) (u : Value) :
    (S.add P R u).reads.length ≤ S.reads.length + keyGrow P u := by
  unfold KR.add keyGrow
  split
  · split
    · next ps hps =>
      split <;> simp [hps]
    · simp
  · simp

theorem add_pool_le (P : Program) (R : Place → ARep) (S : KR) (u : Value) :
    (S.add P R u).pool.length ≤ S.pool.length + 1 := by
  unfold KR.add
  split
  · split
    · split <;> simp
    · simp
  · simp

theorem add_pool_ge (P : Program) (R : Place → ARep) (S : KR) (u : Value) :
    S.pool.length ≤ (S.add P R u).pool.length := by
  unfold KR.add
  split
  · split
    · split <;> simp
    · simp
  · simp

theorem add_starts (P : Program) (R : Place → ARep) (S : KR) (u : Value) :
    (S.add P R u).starts = S.starts ∧ (S.add P R u).every = S.every := by
  unfold KR.add
  split
  · split
    · split <;> simp
    · simp
  · simp

theorem addAll_cons (P : Program) (R : Place → ARep) (S : KR) (u : Value) (us : List Value) :
    S.addAll P R (u :: us) = (S.add P R u).addAll P R us := rfl

theorem addAll_snoc (P : Program) (R : Place → ARep) (S : KR) (us : List Value) (u : Value) :
    S.addAll P R (us ++ [u]) = (S.addAll P R us).add P R u := by
  simp [KR.addAll, List.foldl_append]

theorem addAll_len (P : Program) (R : Place → ARep) :
    ∀ (us : List Value) (S : KR),
      (S.addAll P R us).reads.length ≤ S.reads.length + (us.map (keyGrow P)).sum ∧
      (S.addAll P R us).pool.length ≤ S.pool.length + us.length ∧
      S.pool.length ≤ (S.addAll P R us).pool.length ∧
      (S.addAll P R us).starts = S.starts ∧ (S.addAll P R us).every = S.every
  | [], S => by simp [KR.addAll]
  | u :: us, S => by
    rw [addAll_cons]
    obtain ⟨h1, h2, h3, h4, h5⟩ := addAll_len P R us (S.add P R u)
    have := add_reads_le P R S u
    have := add_pool_le P R S u
    have := add_pool_ge P R S u
    obtain ⟨h6, h7⟩ := add_starts P R S u
    refine ⟨?_, ?_, ?_, by rw [h4, h6], by rw [h5, h7]⟩
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.length_cons]; omega
    · omega

theorem sum_take_succ {l : List Nat} {i : Nat} {a : Nat} (h : l[i]? = some a) :
    (l.take (i + 1)).sum = (l.take i).sum + a := by
  rw [take_succ_of h, List.sum_append]
  simp

theorem sum_take_le (l : List Nat) (i : Nat) : (l.take i).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop i l]
  rw [List.sum_append]
  omega

/-! ## The loop of `choice_of` over the values of an element -/

theorem element_keys_loop1_eq : eval.query.astep.lists.element_keys_loop1 =
    eval.query.astep.lists.element_keys_loop0 := rfl

open Lemma.eval.query.astep.lists

abbrev ScanState := eval.heap.Heap × KeyRun × Option eval.outcome.Place × Usize
abbrev ScanEnd := eval.heap.Heap × KeyRun × Option eval.outcome.Place

def choiceBody (a : At) (xs : alloc.vec.Vec Usize) (z : ScanState) :=
  element_keys_loop0.body a.ctx.program a.ctx.annotations a.ctx.tables a.ctx.request
    a.look.ctx.program a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request
    a.look.reps a.look.limit a.place a.rho xs z.1 z.2.1 z.2.2.1 z.2.2.2

def ChoiceVisit (P : Program) (a : At) (cells : Nat) (xs : alloc.vec.Vec Usize) (reads pool : Nat)
    (z : ScanState) (out : ControlFlow ScanState ScanEnd) :=
  match out with
  | .done _ => True
  | .cont (h,r,_,_) => z.2.1.reads.val.length ≤ reads ∧ z.2.1.pool.val.length < pool ∧
    ∃ x ans, xs.val[z.2.2.2.val]? = some x ∧ choice_of z.1 a x z.2.1 = ok (ans,h,r) ∧
      ∃ grow, z.1.cells.val.length + grow ≤ cells ∧ ChoiceSlice P a z.1 x grow

def ChoiceVisits (P : Program) (a : At) (extra : Nat) (xs : alloc.vec.Vec Usize)
    (reads pool : Nat) (z : ScanState) :=
  Machine.History (choiceBody a xs) (ChoiceVisit P a (z.1.cells.val.length + extra) xs reads pool) z

/-- **`choice_of` over the values of an element** (lines 722 to 727): stops at the first `Err`. -/
theorem choices_loop_spec (atc : eval.query.astep.lists.At) {heap : eval.heap.Heap} {c : Ctx}
    (hn : WfExprs atc.ctx.program.exprs.nodes.val) (hpe : PureEnvR atc.ctx heap c)
    {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep atc.ctx.program.exprs.nodes.val heap atc.look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {xs : alloc.vec.Vec Usize} {us : List Value}
    (hxs : List.Forall₂ (fun (x : Usize) u => ValueRep atc.ctx.program.exprs.nodes.val heap x.val u)
      xs.val us)
    {run : eval.query.astep.lists.KeyRun} {S : KR}
    (hrun : KeyRunRep atc.ctx.program.exprs.nodes.val heap run S)
    (hKP : ∀ u ∈ us, ∀ j, u = .inst j → ∃ ps, keyPlaces c.prog j = some ps)
    (hroomH : heap.cells.val.length + (us.map (keyGrow c.prog)).sum + 2 ^ 45 ≤ Usize.max)
    (hroomR : S.reads.length + (us.map (keyGrow c.prog)).sum ≤ Usize.max)
    (hroomP : S.pool.length + us.length < Usize.max) :
    eval.query.astep.lists.element_keys_loop0 heap atc.ctx.program atc.ctx.annotations
      atc.ctx.tables atc.ctx.request atc.look.ctx.program atc.look.ctx.annotations
      atc.look.ctx.tables atc.look.ctx.request atc.look.reps atc.look.limit atc.place atc.rho run xs
      none 0#usize ⦃ r =>
      ChoiceVisits c.prog atc (us.map (keyGrow c.prog)).sum xs (S.reads.length + (us.map (keyGrow c.prog)).sum)
        (S.pool.length + us.length) (heap,run,none,0#usize) r ∧
      Grew atc.ctx.program.exprs.nodes.val heap r.1 (us.map (keyGrow c.prog)).sum ∧
      (r.2.2 = none → KeyRunRep atc.ctx.program.exprs.nodes.val r.1 r.2.1
          (S.addAll c.prog (fun p => (R p).rep) us) ∧
        ∀ u ∈ us, ∀ j ps, u = .inst j → keyPlaces c.prog j = some ps → KeysLooked gv R ps) ∧
      (∀ q, r.2.2 = some q →
        ∃ u ∈ us, ChoiceErr atc.ctx.program.exprs.nodes.val r.1 gv R c.prog u q) ⦄ := by
  set nodes := atc.ctx.program.exprs.nodes.val with hnodes
  set P := c.prog with hP
  set RA : Place → ARep := fun p => (R p).rep with hRA
  set G := us.map (keyGrow P) with hG
  have hlen := hxs.length_eq
  unfold eval.query.astep.lists.element_keys_loop0
  apply Machine.history
    (measure := fun x : eval.heap.Heap × eval.query.astep.lists.KeyRun ×
        Option eval.outcome.Place × Usize =>
      if x.2.2.1.isSome then 0 else us.length + 1 - x.2.2.2.val)
    (inv := fun x => x.2.2.2.val ≤ us.length ∧ Grew nodes heap x.1 (G.take x.2.2.2.val).sum ∧
      (x.2.2.1 = none → KeyRunRep nodes x.1 x.2.1 (S.addAll P RA (us.take x.2.2.2.val)) ∧
        ∀ u ∈ us.take x.2.2.2.val, ∀ j ps, u = .inst j → keyPlaces P j = some ps →
          KeysLooked gv R ps) ∧
      (∀ q, x.2.2.1 = some q → ∃ u ∈ us, ChoiceErr nodes x.1 gv R P u q))
  · rintro ⟨h, rn, need, j⟩ ⟨hj, hg, hok, herr⟩
    simp only at hj hg hok herr ⊢
    unfold eval.query.astep.lists.element_keys_loop0.body
    cases need with
    | some q =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      refine ⟨trivial,?_, fun h => (by cases h), herr⟩
      exact hg.mono (sum_take_le _ _)
    | none =>
    obtain ⟨hrn, hlk⟩ := hok rfl
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    by_cases hlt : j < alloc.vec.Vec.len xs
    · have hlt' : j.val < us.length := by rw [← hlen]; scalar_tac
      obtain ⟨u, hu⟩ : ∃ u, us[j.val]? = some u := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨x, hxv, hxu⟩ := Lists.forall₂_getElem?_right hxs hu
      simp only [hlt, ↓reduceIte]
      rw [vec_index_ok xs j x hxv, bind_ok]
      have hGj : G[j.val]? = some (keyGrow P u) := by simp [hG, hu]
      have hsumle : (G.take j.val).sum + keyGrow P u ≤ G.sum := by
        rw [← sum_take_succ hGj]; exact sum_take_le _ _
      have hlen2 := addAll_len P RA (us.take j.val) S
      have hGtake : ((us.take j.val).map (keyGrow P)) = G.take j.val := by simp [hG, List.map_take]
      rw [hGtake] at hlen2
      have hjl : (us.take j.val).length = j.val := by simp; omega
      rw [hjl] at hlen2
      have hat : eval.query.astep.lists.At.mk
          (eval.context.Ctx.mk atc.ctx.program atc.ctx.annotations atc.ctx.tables atc.ctx.request)
          (eval.query.astep.Look.mk (eval.context.Ctx.mk atc.look.ctx.program
            atc.look.ctx.annotations atc.look.ctx.tables atc.look.ctx.request) atc.look.reps
            atc.look.limit) atc.place atc.rho = atc := rfl
      rw [hat]
      have hKPu : ∀ j', u = .inst j' → ∃ ps, keyPlaces P j' = some ps ∧
          h.cells.val.length + ps.length + 2 ^ 45 ≤ Usize.max ∧
          (S.addAll P RA (us.take j.val)).reads.length + ps.length ≤ Usize.max := by
        intro j' hj'
        obtain ⟨ps, hps⟩ := hKP u (List.mem_of_getElem? hu) j' hj'
        have hk : keyGrow P u = ps.length := by subst hj'; simp [keyGrow, hps]
        refine ⟨ps, hps, ?_, ?_⟩
        · have := hg.2.2.1; omega
        · omega
      obtain ⟨⟨r2, heap1, run1⟩, hc, slice, hcg, hcok, hcerr⟩ := spec_imp_exists
        (choice_of_spec atc hn (hpe.grew hg) (readRepsRep_mono hg.1 hrr) hsz
          (valueRep_mono (nodesMono_refl _) hg.1 hxu) hrn hKPu (by omega))
      simp only [hc, bind_ok, Std.uncurry_apply_pair]
      have hg' : Grew nodes heap heap1 (G.take (j.val + 1)).sum := by
        rw [sum_take_succ hGj]; exact hg.trans hcg
      have reads := hrn.1.length_eq.le.trans hlen2.1
      have pool := hrn.2.2.2.2.2.length_eq.le.trans hlen2.2.1
      have paid : rn.reads.val.length ≤ S.reads.length + G.sum := by omega
      have size : rn.pool.val.length < S.pool.length + us.length := by omega
      cases r2 with
      | Ok _ =>
        obtain ⟨hrun1, hlk1⟩ := hcok rfl
        simp only [bind_ok]
        step as ⟨j1, hj1⟩
        refine ⟨⟨paid,size,x,_,hxv,hc,keyGrow P u,by dsimp only; have := hg.2.2.1; omega,slice⟩,by scalar_tac, by rw [hj1]; exact hg', fun _ => ⟨?_, ?_⟩, fun q hq => (by cases hq), ?_⟩
        · rw [hj1, take_succ_of hu, addAll_snoc]
          exact hrun1
        · intro u' hu' j' ps hj' hps
          rw [hj1, take_succ_of hu] at hu'
          rcases List.mem_append.mp hu' with hu' | hu'
          · exact hlk u' hu' j' ps hj' hps
          · rw [List.mem_singleton] at hu'
            subst hu'
            exact hlk1 j' ps hj' hps
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          omega
      | Err q =>
        obtain ⟨-, hce⟩ := hcerr q rfl
        simp only [bind_ok]
        step as ⟨j1, hj1⟩
        refine ⟨⟨paid,size,x,_,hxv,hc,keyGrow P u,by dsimp only; have := hg.2.2.1; omega,slice⟩,by scalar_tac, by rw [hj1]; exact hg', fun h => (by cases h), fun q' hq' => ?_, ?_⟩
        · cases hq'
          exact ⟨u, List.mem_of_getElem? hu, hce⟩
        · simp only [Option.isSome_some, Option.isSome_none, ↓reduceIte, Bool.false_eq_true]
          omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : us.length ≤ j.val := by rw [← hlen]; scalar_tac
      have hjl : j.val = us.length := by omega
      have hGl : G.length = us.length := by simp [hG]
      rw [hjl, List.take_length] at hrn hlk
      rw [hjl, ← hGl, List.take_length] at hg
      exact ⟨trivial,hg, fun _ => ⟨hrn, hlk⟩, fun q hq => by cases hq⟩
  · exact ⟨by simp, (Grew.refl hpe.2.2.1).mono (by simp), fun _ => ⟨by simpa [KR.addAll] using hrun,
      by simp⟩, fun q hq => by cases hq⟩

/-! ## `element_keys` -/

/-- The instance values of a set, as `element_keys` copies them. -/
theorem parts_insts_vec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.query.table.Parts} {q : AParts} (h : PartsRep nodes heap p q) :
    alloc.slice.Slice.to_vec core.clone.CloneUsize (alloc.vec.Vec.deref p.insts.items) ⦃ v =>
      List.Forall₂ (fun (x : Usize) u => ValueRep nodes heap x.val u) v.val
        (q.insts.map Value.inst) ⦄ := by
  refine spec_mono (Lemma.Link.to_vec_usize_spec _) ?_
  intro v hv
  obtain ⟨-, ⟨is, ⟨his, -⟩, hf⟩, -⟩ := h
  have hv' : v.val = p.insts.items.val := by rw [hv]; simp [alloc.vec.Vec.deref]
  rw [hv', List.forall₂_map_right_iff]
  rw [← his] at hf
  exact List.forall₂_map_left_iff.mp hf

theorem ite_ok_or (b x : Bool) :
    (if b = true then (ok true : Result Bool) else ok x) = ok (b || x) := by
  cases b <;> rfl

theorem decide_gt_usize (a b : Usize) : decide (a > b) = decide (b.val < a.val) := by
  rw [decide_eq_decide]
  constructor <;> intro h <;> scalar_tac

theorem keyRunRep_every {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {run : eval.query.astep.lists.KeyRun} {S : KR} (h : KeyRunRep nodes heap run S) (b v : Bool) :
    KeyRunRep nodes heap { run with any_violation := v, every := b } { S with viol := v, every := b } :=
  ⟨h.1, h.2.1, rfl, rfl, h.2.2.2.2.1, h.2.2.2.2.2⟩

def InstanceCopy (r : eval.query.table.Rep) : Result (alloc.vec.Vec Usize) :=
  match r with
  | .Top p | .Plain _ p => alloc.slice.Slice.to_vec core.clone.CloneUsize p.insts.items.deref
  | .Single _ => ok (alloc.vec.Vec.new _)

def ElementScanWith
    (visits : alloc.vec.Vec Usize → Nat → Nat → ScanState → ScanEnd → Prop)
    (a : At) (h : eval.heap.Heap) (v k : Usize) (run : KeyRun)
    (extra count : Nat) :=
  ∃ t hv, eval.cells.element h v k = ok (t,hv) ∧
    ((∃ p q, thunk_read hv t = ok (.Err p) ∧ rep_of a.look p = ok (.Err q)) ∨
     ∃ xs start reads top res nr np,
      ((∃ x, thunk_read hv t = ok (.Ok x) ∧ (alloc.vec.Vec.new Usize).push x = ok xs ∧
        reads = run.reads ∧ top = run.any_top) ∨
       (∃ p r, thunk_read hv t = ok (.Err p) ∧ rep_of a.look p = ok (.Ok r) ∧
        run.reads.push p = ok reads ∧ InstanceCopy r = ok xs ∧
        ∃ b, eval.query.decide.may_violation r = ok b ∧
          (if b then if run.any_top then ok true else r.is_top else ok run.any_top) = ok top)) ∧
      run.starts.push run.pool.len = ok start ∧ xs.val.length = count ∧
      nr ≤ run.reads.val.length + 1 + extra ∧ np ≤ run.pool.val.length + count ∧
      element_keys_loop0 hv a.ctx.program a.ctx.annotations a.ctx.tables a.ctx.request
        a.look.ctx.program a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request
        a.look.reps a.look.limit a.place a.rho {run with reads := reads,any_top := top,starts := start}
        xs none 0#usize = ok res ∧
      visits xs nr np
        (hv,{run with reads := reads,any_top := top,starts := start},none,0#usize) res)

abbrev ElementScan (P : Program) (a : At) (h : eval.heap.Heap) (v k : Usize) (run : KeyRun)
    (extra count : Nat) := ElementScanWith (ChoiceVisits P a extra) a h v k run extra count

/-- **`element_keys`** (lines 695 to 734) of the element `t` at `k` of the list: its thunk
(`element`, two cells at most), its place looked up when it is pending (`Err` with the place when
not given), and `choice_of` over its instance values (`Err` of a choice). `Ok` adds `KR.elem`. -/
theorem element_keys_spec (atc : eval.query.astep.lists.At) {heap : eval.heap.Heap} {c : Ctx}
    (hn : WfExprs atc.ctx.program.exprs.nodes.val) (hpe : PureEnvR atc.ctx heap c)
    {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep atc.ctx.program.exprs.nodes.val heap atc.look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {v : Usize} {xv : Value} {ts : List Thunk}
    (hv : ValueRep atc.ctx.program.exprs.nodes.val heap v.val xv) (hts : xv.asList? = some ts)
    {k : Usize} {t : Thunk} (hk : ts[k.val]? = some t)
    {run : eval.query.astep.lists.KeyRun} {S : KR}
    (hrun : KeyRunRep atc.ctx.program.exprs.nodes.val heap run S) (hst : S.starts.length = k.val)
    (hroom0 : heap.cells.val.length + 3 ≤ Usize.max)
    (hKP : (∀ ρ ∈ t.reads, ρ ∈ gv) →
      ∀ u ∈ elemVals (fun p => (R p).rep) t, ∀ j, u = .inst j → ∃ ps, keyPlaces c.prog j = some ps)
    (hroom : (∀ ρ ∈ t.reads, ρ ∈ gv) →
      heap.cells.val.length + 2 + ((elemVals (fun p => (R p).rep) t).map (keyGrow c.prog)).sum +
        2 ^ 45 ≤ Usize.max ∧
      S.reads.length + 1 + ((elemVals (fun p => (R p).rep) t).map (keyGrow c.prog)).sum ≤
        Usize.max ∧
      S.pool.length + (elemVals (fun p => (R p).rep) t).length < Usize.max ∧
      S.starts.length + 1 < Usize.max) :
    eval.query.astep.lists.element_keys heap atc v k run ⦃ r =>
      ElementScan c.prog atc heap v k run
        ((elemVals (fun p => (R p).rep) t).map (keyGrow c.prog)).sum
        (elemVals (fun p => (R p).rep) t).length ∧
      Grew atc.ctx.program.exprs.nodes.val heap r.2.1
        (2 + ((elemVals (fun p => (R p).rep) t).map (keyGrow c.prog)).sum) ∧
      (r.1 = .Ok () → KeyRunRep atc.ctx.program.exprs.nodes.val r.2.1 r.2.2
          (S.elem c.prog (fun p => (R p).rep) t) ∧ (∀ ρ ∈ t.reads, ρ ∈ gv) ∧
        ∀ u ∈ elemVals (fun p => (R p).rep) t, ∀ j ps, u = .inst j → keyPlaces c.prog j = some ps →
          KeysLooked gv R ps) ∧
      (∀ q, r.1 = .Err q →
        (∃ ρ ∈ t.reads, PlaceRep atc.ctx.program.exprs.nodes.val r.2.1 q ρ ∧ ρ ∉ gv) ∨
        ((∀ ρ ∈ t.reads, ρ ∈ gv) ∧ ∃ u ∈ elemVals (fun p => (R p).rep) t,
          ChoiceErr atc.ctx.program.exprs.nodes.val r.2.1 gv R c.prog u q)) ⦄ := by
  set nodes := atc.ctx.program.exprs.nodes.val with hnodes
  have hw := hpe.2.2.1
  have hkl : k.val < ts.length := (List.getElem?_eq_some_iff.mp hk).1
  unfold eval.query.astep.lists.element_keys
  obtain ⟨⟨th, heap1⟩, he, hg1, hth⟩ := spec_imp_exists
    (element_spec (nodes := nodes) heap v k xv ts hw (by omega) hv hts hkl)
  simp only [he, bind_ok, Std.uncurry_apply_pair]
  have htk : ts[k.val] = t := by rw [List.getElem?_eq_getElem hkl] at hk; cases hk; rfl
  rw [htk] at hth
  have hrun1 := keyRunRep_mono hg1.1 hrun
  have hpl : run.pool.val.length = S.pool.length := hrun.2.2.2.2.2.length_eq
  have hsl : run.starts.val.length = S.starts.length := by
    have := congrArg List.length hrun.2.2.2.2.1
    simpa using this
  cases t with
  | ready u =>
    have hgiv : ∀ ρ ∈ (Thunk.ready u).reads, ρ ∈ gv := by simp [Thunk.reads]
    obtain ⟨hrH, hrR, hrP, hrS⟩ := hroom hgiv
    obtain ⟨r0, hr0, x, rfl, hx⟩ := spec_imp_exists (thunk_read_ready (nodes := nodes) hth)
    rw [hr0, bind_ok]
    simp only
    have hsl1 : run.starts.val.length < Usize.max := by omega
    obtain ⟨insts,put,hinsts⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
      (alloc.vec.Vec.new Usize) x (by simp; scalar_tac))
    obtain ⟨v1,start,hv1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec run.starts run.pool.len hsl1)
    rw [put,bind_ok,start,bind_ok]
    have hxs : List.Forall₂ (fun (x : Usize) u => ValueRep nodes heap1 x.val u) insts.val [u] := by
      rw [hinsts]
      exact .cons hx .nil
    have hrunS1 : KeyRunRep nodes heap1 { run with starts := v1 }
        { S with starts := S.starts ++ [S.pool.length] } :=
      ⟨hrun1.1, hrun1.2.1, hrun1.2.2.1, hrun1.2.2.2.1,
        by rw [hv1]; simp [hrun.2.2.2.2.1, alloc.vec.Vec.len, hpl], hrun1.2.2.2.2.2⟩
    simp only [elemVals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.length_cons, List.length_nil, Nat.zero_add] at hrH hrR hrP hKP ⊢
    have hc1 : heap1.cells.val.length ≤ heap.cells.val.length + 2 := hg1.2.2.1
    have hH1 : heap1.cells.val.length + ([u].map (keyGrow c.prog)).sum + 2 ^ 45 ≤ Usize.max := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
    have hR1 : S.reads.length + ([u].map (keyGrow c.prog)).sum ≤ Usize.max := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
    have hP1 : S.pool.length + [u].length < Usize.max := by
      simp only [List.length_cons, List.length_nil]; omega
    obtain ⟨⟨heap2, run1, need⟩, hl, visits, hg2, hok2, herr2⟩ := spec_imp_exists
      (choices_loop_spec atc hn (hpe.grew hg1) (readRepsRep_mono hg1.1 hrr) hsz hxs hrunS1
        (hKP hgiv) hH1 hR1 hP1)
    simp only [hl, bind_ok, Std.uncurry_apply_pair]
    have scan : ElementScan c.prog atc heap v k run (keyGrow c.prog u) 1 :=
      ⟨th,heap1,he,.inr ⟨insts,v1,run.reads,run.any_top,_,S.reads.length + keyGrow c.prog u,S.pool.length + 1,.inl ⟨x,hr0,put,rfl,rfl⟩,
        start,hxs.length_eq,by simp [hrun.1.length_eq],by simp [hpl],hl,by simpa using visits⟩⟩
    have hg12 : Grew nodes heap heap2 (2 + keyGrow c.prog u) := by
      have := hg1.trans hg2
      simpa using this
    cases need with
    | some q =>
      simp only [spec_ok]
      refine ⟨scan,hg12, fun h => (by cases h), fun q' hq' => Or.inr ⟨hgiv, ?_⟩⟩
      cases hq'
      obtain ⟨u', hu', hce⟩ := herr2 q rfl
      exact ⟨u', by simpa using hu', hce⟩
    | none =>
      obtain ⟨hR2, hlk2⟩ := hok2 rfl
      obtain ⟨-, -, -, hst2, hev2⟩ := addAll_len c.prog (fun p => (R p).rep) [u] { S with starts := S.starts ++ [S.pool.length] }
      simp only [ite_ok_or, bind_ok, Bool.or_false]
      have hlk' : ∀ u' ∈ [u], ∀ j ps, u' = .inst j → keyPlaces c.prog j = some ps → KeysLooked gv R ps :=
        hlk2
      cases hev : run1.every with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨scan,hg12, fun _ => ⟨?_, hgiv, by simpa using hlk'⟩, fun q hq => by cases hq⟩
        refine ⟨hR2.1, hR2.2.1, hR2.2.2.1, ?_, hR2.2.2.2.2.1, hR2.2.2.2.2.2⟩
        simp only [KR.elem]
        rw [← hR2.2.2.2.1, hev]
        simp
      | true =>
        simp only [↓reduceIte]
        have hstk : (run1.starts.val.map (·.val))[k.val]? = some S.pool.length := by
          rw [hR2.2.2.2.2.1, hst2]
          simp [hst]
        rw [List.getElem?_map] at hstk
        obtain ⟨y, hy, hyv⟩ : ∃ y, run1.starts.val[k.val]? = some y ∧ y.val = S.pool.length := by
          cases hh : run1.starts.val[k.val]? with
          | none => rw [hh] at hstk; cases hstk
          | some y => rw [hh] at hstk; exact ⟨y, rfl, by simpa using hstk⟩
        rw [Lists.vec_index_ok run1.starts k y hy, bind_ok, spec_ok]
        refine ⟨scan,hg12, fun _ => ⟨?_, hgiv, by simpa using hlk'⟩, fun q hq => by cases hq⟩
        refine ⟨hR2.1, hR2.2.1, hR2.2.2.1, ?_, hR2.2.2.2.2.1, hR2.2.2.2.2.2⟩
        simp only [KR.elem]
        rw [← hR2.2.2.2.1, hev, decide_gt_usize, hyv]
        have hpl2 := hR2.2.2.2.2.2.length_eq
        simp [alloc.vec.Vec.len, hpl2]
  | pending e Ψ =>
    obtain ⟨r0, hr0, p, rfl, hp⟩ := spec_imp_exists (thunk_read_pending (nodes := nodes) hth)
    rw [hr0, bind_ok]
    simp only
    obtain ⟨r1, hr1, herr1, hok1⟩ := spec_imp_exists
      (rep_of_spec hn hg1.2.1 (readRepsRep_mono hg1.1 hrr) hp)
    rw [hr1, bind_ok]
    cases r1 with
    | Err q =>
      obtain ⟨rfl, hq⟩ := (herr1 q).mp rfl
      simp only [branch_err', bind_ok, from_residual_err']
      rw [spec_ok]
      refine ⟨⟨th,heap1,he,.inl ⟨q,q,hr0,hr1⟩⟩,hg1.mono (by omega), fun h => (by cases h), fun q' hq' => Or.inl ?_⟩
      cases hq'
      exact ⟨_, List.mem_singleton_self _, hp, hq⟩
    | Ok val =>
      obtain ⟨hin, hval⟩ := hok1 val rfl
      have hgiv : ∀ ρ ∈ (Thunk.pending e Ψ).reads, ρ ∈ gv := by
        intro ρ hρ
        simp only [Thunk.reads, List.mem_singleton] at hρ
        subst hρ
        exact hin
      obtain ⟨hrH, hrR, hrP, hrS⟩ := hroom hgiv
      simp only [branch_ok', bind_ok]
      have hrl : run.reads.val.length < Usize.max := by
        rw [hrun.1.length_eq]; omega
      obtain ⟨v1,read,hv1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec run.reads p hrl)
      rw [read,bind_ok]
      obtain ⟨b, hbe, hbv⟩ := spec_imp_exists (QueryDecide.may_violation_spec hval)
      rw [hbe, bind_ok]
      subst hbv
      obtain ⟨bt, hbt, hbtv⟩ := spec_imp_exists (rep_is_top_spec hval)
      have hb1 : (if (R ⟨Ψ, e⟩).rep.mayViolation = true then
            (if run.any_top = true then ok true else eval.query.table.Rep.is_top val)
          else ok run.any_top) =
          ok (run.any_top || ((R ⟨Ψ, e⟩).rep.mayViolation && (R ⟨Ψ, e⟩).rep.isTop)) := by
        rw [hbt, isTop_of hbtv]
        cases (R ⟨Ψ, e⟩).rep.mayViolation <;> cases run.any_top <;> rfl
      rw [hb1, bind_ok]
      have hsl1 : run.starts.val.length < Usize.max := by omega
      refine spec_bind (QueryWorld.with_call (P := fun insts : alloc.vec.Vec Usize =>
        List.Forall₂ (fun (x : Usize) u => ValueRep nodes heap1 x.val u) insts.val
          ((R ⟨Ψ, e⟩).rep.parts.insts.map Value.inst)) ?_) ?_
      · split
        · next parts =>
          cases hA : (R ⟨Ψ, e⟩).rep with
          | top q => rw [hA] at hval; exact parts_insts_vec hval
          | single _ => rw [hA] at hval; exact hval.elim
          | plain _ _ => rw [hA] at hval; exact hval.elim
        · next r =>
          cases hA : (R ⟨Ψ, e⟩).rep with
          | top q => rw [hA] at hval; exact hval.elim
          | single _ => simp [ARep.parts, AParts.empty, alloc.vec.Vec.new]
          | plain _ _ => rw [hA] at hval; exact hval.elim
        · next f parts =>
          cases hA : (R ⟨Ψ, e⟩).rep with
          | top q => rw [hA] at hval; exact hval.elim
          | single _ => rw [hA] at hval; exact hval.elim
          | plain g q => rw [hA] at hval; exact parts_insts_vec hval.2
      · rintro insts ⟨copy,hxs⟩
        obtain ⟨v2,start,hv2⟩ := spec_imp_exists (alloc.vec.Vec.push_spec run.starts run.pool.len hsl1)
        rw [start,bind_ok]
        have hrunS1 : KeyRunRep nodes heap1
            (eval.query.astep.lists.KeyRun.mk v1 (run.any_top || ((R ⟨Ψ, e⟩).rep.mayViolation && (R ⟨Ψ, e⟩).rep.isTop))
              run.any_violation run.every v2 run.pool)
            (KR.mk (S.reads ++ [⟨Ψ, e⟩]) (S.top || ((R ⟨Ψ, e⟩).rep.mayViolation && (R ⟨Ψ, e⟩).rep.isTop)) S.viol S.every
              (S.starts ++ [S.pool.length]) S.pool) :=
          ⟨by rw [hv1]; exact List.rel_append hrun1.1 (.cons hp .nil),
            by simp [hrun.2.1], hrun1.2.2.1, hrun1.2.2.2.1,
            by rw [hv2]; simp [hrun.2.2.2.2.1, alloc.vec.Vec.len, hpl], hrun1.2.2.2.2.2⟩
        simp only [elemVals] at hrH hrR hrP hKP ⊢
        rw [element_keys_loop1_eq]
        have hc1 : heap1.cells.val.length ≤ heap.cells.val.length + 2 := hg1.2.2.1
        have hH1 : heap1.cells.val.length +
            (((R ⟨Ψ, e⟩).rep.parts.insts.map Value.inst).map (keyGrow c.prog)).sum + 2 ^ 45 ≤ Usize.max := by
          omega
        have hR1 : (S.reads ++ [(⟨Ψ, e⟩ : Place)]).length +
            (((R ⟨Ψ, e⟩).rep.parts.insts.map Value.inst).map (keyGrow c.prog)).sum ≤ Usize.max := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        obtain ⟨⟨heap2, run1, need⟩, hl, visits, hg2, hok2, herr2⟩ := spec_imp_exists
          (choices_loop_spec atc hn (hpe.grew hg1) (readRepsRep_mono hg1.1 hrr) hsz hxs hrunS1
            (hKP hgiv) hH1 hR1 hrP)
        simp only [hl, bind_ok, Std.uncurry_apply_pair]
        have scan : ElementScan c.prog atc heap v k run
            (((R ⟨Ψ,e⟩).rep.parts.insts.map Value.inst).map (keyGrow c.prog)).sum
            ((R ⟨Ψ,e⟩).rep.parts.insts.map Value.inst).length := by
          refine ⟨th,heap1,he,.inr ⟨insts,v2,v1,_,_,_,_,.inr ⟨p,val,hr0,hr1,read,?_,_,hbe,hb1⟩,
            start,hxs.length_eq,?_,?_,hl,visits⟩⟩
          · cases val <;> exact copy
          · simp [hrun.1.length_eq]
          · simp [hpl]
        have hg12 := hg1.trans hg2
        cases need with
        | some q =>
          simp only [spec_ok]
          refine ⟨scan,hg12, fun h => (by cases h), fun q' hq' => Or.inr ⟨hgiv, ?_⟩⟩
          cases hq'
          exact herr2 q rfl
        | none =>
          obtain ⟨hR2, hlk2⟩ := hok2 rfl
          obtain ⟨-, -, -, hst2, hev2⟩ := addAll_len c.prog (fun p => (R p).rep)
            ((R ⟨Ψ, e⟩).rep.parts.insts.map Value.inst)
            (KR.mk (S.reads ++ [⟨Ψ, e⟩]) (S.top || ((R ⟨Ψ, e⟩).rep.mayViolation && (R ⟨Ψ, e⟩).rep.isTop)) S.viol S.every
              (S.starts ++ [S.pool.length]) S.pool)
          simp only [ite_ok_or, bind_ok]
          cases hev : run1.every with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
            refine ⟨scan,hg12, fun _ => ⟨?_, hgiv, hlk2⟩, fun q hq => by cases hq⟩
            refine ⟨hR2.1, hR2.2.1, ?_, ?_, hR2.2.2.2.2.1, hR2.2.2.2.2.2⟩
            · simp only [KR.elem]
              rw [← hR2.2.2.1]
            · simp only [KR.elem]
              rw [← hR2.2.2.2.1, hev]
              simp
          | true =>
            simp only [↓reduceIte]
            cases hmv : (R ⟨Ψ, e⟩).rep.mayViolation with
            | true =>
              simp only [↓reduceIte, spec_ok]
              refine ⟨scan,hg12, fun _ => ⟨?_, hgiv, hlk2⟩, fun q hq => by cases hq⟩
              refine ⟨hR2.1, hR2.2.1, ?_, ?_, hR2.2.2.2.2.1, hR2.2.2.2.2.2⟩
              · simp only [KR.elem]
                rw [← hR2.2.2.1]; simp [hmv]
              · simp only [KR.elem]
                rw [← hR2.2.2.2.1, hev]; simp [hmv]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hstk : (run1.starts.val.map (·.val))[k.val]? = some S.pool.length := by
                rw [hR2.2.2.2.2.1, hst2]
                simp [hst]
              rw [List.getElem?_map] at hstk
              obtain ⟨y, hy, hyv⟩ : ∃ y, run1.starts.val[k.val]? = some y ∧ y.val = S.pool.length := by
                cases hh : run1.starts.val[k.val]? with
                | none => rw [hh] at hstk; cases hstk
                | some y => rw [hh] at hstk; exact ⟨y, rfl, by simpa using hstk⟩
              rw [Lists.vec_index_ok run1.starts k y hy, bind_ok, spec_ok]
              refine ⟨scan,hg12, fun _ => ⟨?_, hgiv, hlk2⟩, fun q hq => by cases hq⟩
              refine ⟨hR2.1, hR2.2.1, ?_, ?_, hR2.2.2.2.2.1, hR2.2.2.2.2.2⟩
              · simp only [KR.elem]
                rw [← hR2.2.2.1]; simp [hmv]
              · simp only [KR.elem]
                rw [← hR2.2.2.2.1, hev, decide_gt_usize, hyv]
                have hpl2 := hR2.2.2.2.2.2.length_eq
                simp [alloc.vec.Vec.len, hpl2, hmv]

end Lemma.Link.QueryLists
