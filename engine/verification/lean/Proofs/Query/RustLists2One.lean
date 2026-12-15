module
public import Proofs.Machine.History

public import Proofs.Query.RustLists2Values
public import Proofs.Query.RustLists2Odo
public import Proofs.Query.RustLists1Join
public import Proofs.Query.RustOutcome
public import Proofs.Steps.StepKeyedOut
public import Proofs.Query.RustSearchLoopAcc

/-! Part C8 of goal 5, run 6: **`keyed_values` over one row** (`astep/lists.rs`).

When every element has one choice whose key places may all be values (`spans` of length one each)
and every key place one value (`key_values_of` of length one), the odometers of `keyed_values`
visit one pick: all zeros (`advance` of all-zero picks under lengths one is `false`). This is the
case of `unique` and `index` over a pinned list in a query world: a place that is not `Top` has at
most one outcome (`pinned_unique`), so its set has at most one value.

- `advance_ones`: `advance` of zeros under ones gives `false`.
- `inst_lens_spec`: the loop of the span lengths.
- `kv_inner_spec`: the inner odometer (`keyed_values_loop1_loop1`): one row, `keyed_out`, its rep
  joined.
- `keyed_values_one_spec`: `keyed_values`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide

/-- `advance` of a pick of zeros under lengths of one: no next pick. -/
theorem advance_ones (pick lens : Slice Usize) {k : Nat}
    (hp : pick.val.map (·.val) = List.replicate k 0) (hl : lens.val.map (·.val) = List.replicate k 1) :
    eval.query.astep.lists.advance pick lens ⦃ r => r.1 = false ⦄ := by
  have hv : List.Forall₂ (· < ·) (pick.val.map (·.val)) (lens.val.map (·.val)) := by
    rw [hp, hl]
    have := f2_zero_valid (l := List.replicate k 1) (by simp)
    simpa using this
  refine spec_mono (advance_spec pick lens hv) ?_
  rintro ⟨b, s⟩ ⟨-, ht, -⟩
  cases b with
  | false => rfl
  | true =>
    obtain ⟨hv', hr⟩ := ht rfl
    have hlt := odoRank_lt hv'
    have h0 : odoRank (pick.val.map (·.val)) (lens.val.map (·.val)) = 0 := by
      rw [hp, hl]
      have := odoRank_zero (List.replicate k 1)
      simpa using this
    rw [hr, h0, hl] at hlt
    simp at hlt

/-- **The lengths of the spans** (lines 823 to 826). -/
theorem inst_lens_spec (spans : Slice (alloc.vec.Vec Usize)) (n : Usize)
    (hn : n.val = spans.val.length) :
    eval.query.astep.lists.keyed_values_loop0 spans n (alloc.vec.Vec.new Usize) 0#usize ⦃ v =>
      v.val.map (·.val) = spans.val.map (fun s => s.val.length) ⦄ := by
  unfold eval.query.astep.lists.keyed_values_loop0
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec Usize × Usize => n.val - x.2.val)
    (inv := fun x => x.2.val ≤ n.val ∧
      x.1.val.map (·.val) = (spans.val.take x.2.val).map (fun s => s.val.length))
  · rintro ⟨v, k⟩ ⟨hk, hv⟩
    simp only at hk hv ⊢
    unfold eval.query.astep.lists.keyed_values_loop0.body
    by_cases hlt : k < n
    · have hlt' : k.val < spans.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      have hsi := slice_index_ok spans k spans.val[k.val] (List.getElem?_eq_getElem hlt')
      simp only [hsi, bind_ok]
      have hvl : v.val.length = k.val := by
        have := congrArg List.length hv
        simp only [List.length_map, List.length_take] at this
        omega
      step as ⟨v1, hv1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv1, hk1, List.map_append, hv, take_succ_of (List.getElem?_eq_getElem hlt'),
        List.map_append]
      simp [alloc.vec.Vec.len]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : spans.val.length ≤ k.val := by scalar_tac
      rw [List.take_of_length_le hin] at hv
      exact hv
  · exact ⟨by simp, by simp [alloc.vec.Vec.new]⟩

open Lemma.eval.query.astep Lemma.eval.query.astep.lists

/-- The actual flat input and the planning facts used at the call to keyed_out. -/
def KeyInput (ctx : eval.context.Ctx) (h : eval.heap.Heap) (vs : Slice Usize) :=
  ∃ P xs, ProgramRep ctx.program P ∧ ValuesRep ctx.program.exprs.nodes.val h vs xs ∧
    ∀ rl, P.parseRows xs.length xs = some rl →
      rl.length ≤ 2^30 ∧ ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2

def InnerPick (heap : eval.heap.Heap) (ctx : eval.context.Ctx) (place : eval.outcome.Place)
    (pool : Slice Choice) (index : Bool) (g : Gathered) (n : Usize) (chosen : alloc.vec.Vec Usize)
    (values : alloc.vec.Vec (alloc.vec.Vec Usize)) (lens pick : alloc.vec.Vec Usize)
    (h : eval.heap.Heap) (out : Gathered) :=
  ∃ vs o O rp s, keyed_values_loop1_loop1_loop0 pool n chosen values pick
      (alloc.vec.Vec.new _) 0#usize 0#usize = ok vs ∧ vs.val.length ≤ 2^51 ∧
    eval.keyed.keyed_out ctx heap place.frame index vs.deref = ok (some o,h) ∧
    KeyInput ctx heap vs.deref ∧ OutcomeRep ctx.program.exprs.nodes.val h o O ∧
    eval.query.table.Rep.of_outcome h o = ok rp ∧ g.join_rep rp = ok out ∧
    advance pick.slice lens.deref = ok (false,s)

/-- **The inner odometer over one row** (lines 848 to 870): with every key place of one value, the
row of the chosen instances and their key values is one row `xs`; `keyed_out` gives its outcome,
which is joined into the gathered rep, and `advance` of the zero pick stops. -/
theorem kv_inner_spec (hraise : KdRaiseAllR) (heap : eval.heap.Heap) (p : ir.program.Program)
    (a : ir.annotations.Annotations) (t : eval.context.Tables) (r : eval.request.Request)
    (p1 : eval.outcome.Place) (pool : Slice eval.query.astep.lists.Choice) (index : Bool)
    (g : eval.query.astep.Gathered) (n : Usize) (chosen : alloc.vec.Vec Usize)
    (key_values : alloc.vec.Vec (alloc.vec.Vec Usize)) (key_lens key_pick : alloc.vec.Vec Usize)
    (c : Ctx) (Φ : Ir.Frame) (xs : List Value) {A : ARep} {rs : List Place} {any : Bool}
    {T : Outcome → Prop}
    (hpe : PureEnvR ⟨p, a, t, r⟩ heap c) (hbig : 2 ^ 60 ≤ Usize.max)
    (hΦ : FrameRep p.exprs.nodes.val heap p1.frame.val Φ)
    (hn : n.val = chosen.val.length) (hc : ∀ c ∈ chosen.val, c.val < pool.val.length)
    (hkv1 : ∀ v ∈ key_values.val, v.val.length = 1)
    (hkp : key_pick.val.map (·.val) = List.replicate key_values.val.length 0)
    (hkl : key_lens.val.map (·.val) = List.replicate key_values.val.length 1)
    (htot : ((chosen.val.map (·.val)).map (poolCount pool.val)).sum = key_values.val.length)
    (hroomR : chosen.val.length + key_values.val.length < Usize.max)
    (hxs : List.Forall₂ (ValueRep p.exprs.nodes.val heap)
      (asm ((chosen.val.map (·.val)).map (poolInst pool.val))
        ((chosen.val.map (·.val)).map (poolCount pool.val)) (idsOf key_values.val)
        (key_pick.val.map (·.val))) xs)
    (hx51 : xs.length ≤ 2 ^ 51)
    (hrl : ∀ rl, c.prog.parseRows xs.length xs = some rl → rl.length ≤ 2 ^ 30)
    (hcap : ∀ rl, c.prog.parseRows xs.length xs = some rl → (KdReqs index rl).length < Usize.max)
    (hroom : heap.cells.val.length + Kd2OutGrowth c Φ index xs + 1 < Usize.max)
    (hlast : ∀ rl, c.prog.parseRows xs.length xs = some rl → ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2)
    (hsome : (keyedOut c Φ index xs).isSome)
    (hg : GatheredRep p.exprs.nodes.val heap g A rs any) (hA : Exact (Clo T) A)
    (hsz : A.size + 3 ≤ Usize.max) :
    eval.query.astep.lists.keyed_values_loop1_loop1 heap p a t r p1 pool index g n chosen
      key_values key_lens key_pick true ⦃ x =>
      InnerPick heap ⟨p,a,t,r⟩ p1 pool index g n chosen key_values key_lens key_pick x.1 x.2.2 ∧
      Grew p.exprs.nodes.val heap x.1 (Kd2OutGrowth c Φ index xs) ∧ x.2.1 = p1 ∧
      ∃ O, keyedOut c Φ index xs = some O ∧ ∃ C, GatheredRep p.exprs.nodes.val x.1 x.2.2 C rs true ∧
        Exact (Clo (Union T (· = O))) C ∧ C.size ≤ A.size + 1 ⦄ := by
  unfold eval.query.astep.lists.keyed_values_loop1_loop1
  set nodes := p.exprs.nodes.val with hnodes
  set Q : eval.heap.Heap × eval.query.astep.Gathered → Prop := fun y =>
      InnerPick heap ⟨p,a,t,r⟩ p1 pool index g n chosen key_values key_lens key_pick y.1 y.2 ∧
    Grew nodes heap y.1 (Kd2OutGrowth c Φ index xs) ∧
      ∃ O, keyedOut c Φ index xs = some O ∧ ∃ C, GatheredRep nodes y.1 y.2 C rs true ∧
        Exact (Clo (Union T (· = O))) C ∧ C.size ≤ A.size + 1 with hQ
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.query.astep.Gathered × alloc.vec.Vec Usize × Bool =>
      if x.2.2.2 then 1 else 0)
    (inv := fun x => (x.2.2.2 = true ∧ heap = x.1 ∧ g = x.2.1 ∧ key_pick = x.2.2.1) ∨
      (x.2.2.2 = false ∧ Q (x.1, x.2.1)))
  · rintro ⟨h0, g0, kp0, b0⟩ hinv
    unfold eval.query.astep.lists.keyed_values_loop1_loop1.body
    rcases hinv with ⟨hb, hh, hg0, hk0⟩ | ⟨hb, hq⟩
    · simp only at hb hh hg0 hk0
      subst hb hh hg0 hk0
      simp only [↓reduceIte]
      have hval : ∀ i (h1 : i < key_values.val.length) (h2 : i < key_pick.val.length),
          key_pick.val[i].val < key_values.val[i].val.length := by
        intro i h1 h2
        have he : (key_pick.val.map (·.val))[i]'(by simpa using h2) = 0 := by
          simp only [hkp, List.getElem_replicate]
        simp only [List.getElem_map] at he
        rw [he, hkv1 _ (List.getElem_mem h1)]
        omega
      have hlen : key_values.val.length = key_pick.val.length := by
        have := congrArg List.length hkp
        simp only [List.length_map, List.length_replicate] at this
        omega
      obtain ⟨vs,row,hvs⟩ := spec_imp_exists
        (row_loop_spec pool n chosen key_values key_pick hn hc hlen htot hval hroomR)
      rw [row,bind_ok]
      have hvr : ValuesRep nodes heap (alloc.vec.Vec.deref vs) xs := by
        unfold ValuesRep
        rw [deref_val, hvs]
        exact hxs
      refine spec_bind (QueryWorld.with_call (kd2_keyed_out_spec hraise ⟨p, a, t, r⟩ heap c p1.frame Φ index
        (alloc.vec.Vec.deref vs) xs hpe hbig hΦ hvr hx51 hrl hcap hroom hlast)) ?_
      rintro ⟨o, heap1⟩ ⟨generated,⟨hgr, hor⟩⟩
      obtain ⟨O, hO⟩ := Option.isSome_iff_exists.mp hsome
      rw [hO] at hor
      cases o with
      | none => exact hor.elim
      | some o1 =>
      refine spec_bind (QueryWorld.with_call (rep_of_outcome_spec hgr.2.1 hor)) ?_
      intro rp ⟨made,hrp⟩
      have hg1 := gatheredRep_mono hgr.1 hg
      have hBs := ofOutcome_size O
      refine spec_bind (QueryWorld.with_call (gathered_join_rep_spec hgr.2.1 hg1 hrp (by omega) hA
        (exact_clo (aRep_ofOutcome_exact O)))) ?_
      rintro g1 ⟨joined,C, hC, hCx, hCs⟩
      have hdm : lift (alloc.vec.Vec.deref_mut key_pick) =
          ok (key_pick.slice, fun s => ({ slice := s } : alloc.vec.Vec Usize)) := rfl
      rw [hdm, bind_ok]
      have hkl' : (alloc.vec.Vec.deref key_lens).val.map (·.val) =
          List.replicate key_values.val.length 1 := by rw [deref_val]; exact hkl
      have hkp' : key_pick.slice.val.map (·.val) = List.replicate key_values.val.length 0 := hkp
      refine spec_bind (QueryWorld.with_call (advance_ones key_pick.slice (alloc.vec.Vec.deref key_lens) hkp' hkl')) ?_
      rintro ⟨b1, s3⟩ ⟨advanced,hb1⟩
      simp only at hb1
      subst hb1
      show (ok (cont (heap1, g1, ({ slice := s3 } : alloc.vec.Vec Usize), false)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      refine ⟨Or.inr ⟨by simp, ?_, hgr, O, hO, C, hC, hCx, by omega⟩, by simp⟩
      exact ⟨vs,o1,O,rp,s3,row,by rw [← List.length_map (f := fun x : Usize => x.val),hvs,hxs.length_eq]; exact hx51,
        generated,⟨c.prog,xs,hpe.1,hvr,fun rl eq => ⟨hrl rl eq,hlast rl eq⟩⟩,hor,made,joined,advanced⟩
    · simp only at hb hq
      subst b0
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨hq.1,hq.2.1,trivial,hq.2.2⟩
  · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩

/-! ## One pick of the instances -/

/-- The choices of the zero pick: the first entry of each span. -/
def oneChosen (spans : List (alloc.vec.Vec Usize)) : List Nat :=
  chosenOf (idsOf spans) (List.replicate spans.length 0)

/-- The value vectors of the key places of the zero pick, in order. -/
def oneKVs (pool : List eval.query.astep.lists.Choice) (spans : List (alloc.vec.Vec Usize))
    (KVv : eval.outcome.Place → alloc.vec.Vec Usize) : List (alloc.vec.Vec Usize) :=
  (oneChosen spans).flatMap (fun c => (poolKeys pool c).map KVv)

/-- The flat row of the zero pick under the zero key pick. -/
def oneRow (pool : List eval.query.astep.lists.Choice) (spans : List (alloc.vec.Vec Usize))
    (KVv : eval.outcome.Place → alloc.vec.Vec Usize) : List Nat :=
  asm ((oneChosen spans).map (poolInst pool)) ((oneChosen spans).map (poolCount pool))
    (idsOf (oneKVs pool spans KVv)) (List.replicate (oneKVs pool spans KVv).length 0)

theorem chosenOf_mem : ∀ {S : List (List Nat)} {ip : List Nat},
    List.Forall₂ (fun i (s : List Nat) => i < s.length) ip S →
    ∀ x ∈ chosenOf S ip, ∃ s ∈ S, x ∈ s
  | [], [], _, x, hx => by simp [chosenOf] at hx
  | s :: S, i :: ip, h, x, hx => by
    cases h with
    | cons h0 h1 =>
      simp only [chosenOf, List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with hx | hx
      · refine ⟨s, by simp, ?_⟩
        rw [hx, List.getD_eq_getElem _ _ h0]
        exact List.getElem_mem h0
      · obtain ⟨s', hs', hx'⟩ := chosenOf_mem h1 x hx
        exact ⟨s', List.mem_cons_of_mem _ hs', hx'⟩

theorem f2_zero_lt {β : Type} (len : β → Nat) : ∀ (l : List β), (∀ s ∈ l, len s = 1) →
    List.Forall₂ (fun (i : Nat) s => i < len s) (List.replicate l.length 0) l
  | [], _ => .nil
  | s :: l, h => by
    simp only [List.length_cons, List.replicate_succ]
    exact .cons (by rw [h s (by simp)]; omega)
      (f2_zero_lt len l (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')))

theorem f2_zero_lt_usize : ∀ (l : List (alloc.vec.Vec Usize)), (∀ s ∈ l, s.val.length = 1) →
    List.Forall₂ (fun (x : Usize) (s : alloc.vec.Vec Usize) => x.val < s.val.length)
      (List.replicate l.length 0#usize) l
  | [], _ => .nil
  | s :: l, h => by
    simp only [List.length_cons, List.replicate_succ]
    exact .cons (by rw [h s (by simp)]; simp)
      (f2_zero_lt_usize l (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')))

theorem oneChosen_mem {spans : List (alloc.vec.Vec Usize)} (hsp1 : ∀ s ∈ spans, s.val.length = 1)
    {x : Nat} (hx : x ∈ oneChosen spans) : ∃ s ∈ spans, ∃ c ∈ s.val, c.val = x := by
  have h2 : List.Forall₂ (fun i (s : List Nat) => i < s.length) (List.replicate spans.length 0)
      (idsOf spans) := by
    have h := f2_zero_lt List.length (idsOf spans) (by
      intro s hs
      simp only [idsOf, List.mem_map] at hs
      obtain ⟨s', hs', rfl⟩ := hs
      simpa using hsp1 s' hs')
    rwa [idsOf_length] at h
  obtain ⟨s', hs', hx'⟩ := chosenOf_mem h2 x hx
  simp only [idsOf, List.mem_map] at hs'
  obtain ⟨s, hs, rfl⟩ := hs'
  simp only [List.mem_map] at hx'
  obtain ⟨c, hc, rfl⟩ := hx'
  exact ⟨s, hs, c, hc, rfl⟩

theorem oneChosen_length (spans : List (alloc.vec.Vec Usize)) :
    (oneChosen spans).length = spans.length := by
  simp [oneChosen, chosenOf, idsOf]

def OuterPick (h : eval.heap.Heap) (a : At) (pool : Slice Choice) (spans : Slice (alloc.vec.Vec Usize))
    (index : Bool) (g : Gathered) (n : Usize) (lens pick : alloc.vec.Vec Usize) (count : Nat)
    (hv : eval.heap.Heap) (out : Gathered) :=
  ∃ ch vs ls kp s, keyed_values_loop1_loop0 a.ctx.program a.ctx.annotations a.ctx.tables
      a.ctx.request a.look.ctx.program a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request
      a.look.reps a.look.limit a.place a.rho pool spans n pick
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = ok (ch,vs,ls) ∧
    ch.val.length = spans.val.length ∧ vs.val.length = count ∧
    (∀ v ∈ vs.val, v.val.length = 1 ∧ ∃ q, key_values_of a q = ok v) ∧
    ls.val.map (·.val) = List.replicate vs.val.length 1 ∧
    alloc.vec.from_elem core.clone.CloneUsize 0#usize vs.len = ok kp ∧
    kp.val.map (·.val) = List.replicate vs.val.length 0 ∧
    InnerPick h a.ctx a.place pool index g n ch vs ls kp hv out ∧
    advance pick.slice lens.deref = ok (false,s)

def ProductData (h : eval.heap.Heap) (a : At) (pool : Slice Choice) (spans : Slice (alloc.vec.Vec Usize))
    (index : Bool) (g : Gathered) (count : Nat) (hv : eval.heap.Heap) (out : Gathered) :=
  ∃ lens pick, keyed_values_loop0 spans spans.len (alloc.vec.Vec.new _) 0#usize = ok lens ∧
    lens.val.map (·.val) = List.replicate spans.val.length 1 ∧
    alloc.vec.from_elem core.clone.CloneUsize 0#usize spans.len = ok pick ∧
    pick.val = List.replicate spans.val.length 0#usize ∧
    OuterPick h a pool spans index g spans.len lens pick count hv out

/-- **The outer odometer over one pick** (lines 829 to 872): the spans of length one give one pick
of instances, its row is `oneRow`, and `advance` stops. -/
theorem kv_outer_spec (hraise : KdRaiseAllR) (heap : eval.heap.Heap) (p : ir.program.Program)
    (a : ir.annotations.Annotations) (t : eval.context.Tables) (r : eval.request.Request)
    (p1 : ir.program.Program) (a1 : ir.annotations.Annotations) (t1 : eval.context.Tables)
    (r1 : eval.request.Request) (rr : eval.query.astep.ReadReps) (i : Usize)
    (place rho : eval.outcome.Place) (pool : Slice eval.query.astep.lists.Choice)
    (spans : Slice (alloc.vec.Vec Usize)) (index : Bool) (g : eval.query.astep.Gathered) (n : Usize)
    (inst_lens inst_pick : alloc.vec.Vec Usize)
    (c : Ctx) (Φ : Ir.Frame) (xs : List Value) {A : ARep} {rs : List Place} {any : Bool}
    {T : Outcome → Prop} (KVv : eval.outcome.Place → alloc.vec.Vec Usize)
    (hpe : PureEnvR ⟨p, a, t, r⟩ heap c) (hbig : 2 ^ 60 ≤ Usize.max)
    (hΦ : FrameRep p.exprs.nodes.val heap place.frame.val Φ)
    (hn : n.val = spans.val.length)
    (hil : inst_lens.val.map (·.val) = List.replicate spans.val.length 1)
    (hip : inst_pick.val = List.replicate spans.val.length 0#usize)
    (hsp1 : ∀ s ∈ spans.val, s.val.length = 1)
    (hsp : ∀ s ∈ spans.val, ∀ c ∈ s.val, c.val < pool.val.length)
    (hKV : ∀ s ∈ spans.val, ∀ c ∈ s.val, ∀ (hc : c.val < pool.val.length),
      ∀ q ∈ pool.val[c.val].keys.val,
        eval.query.astep.lists.key_values_of (mkAt p a t r p1 a1 t1 r1 rr i place rho) q = ok (KVv q))
    (hKV1 : ∀ s ∈ spans.val, ∀ c ∈ s.val, ∀ (hc : c.val < pool.val.length),
      ∀ q ∈ pool.val[c.val].keys.val, (KVv q).val.length = 1)
    (hroomR : spans.val.length + (oneKVs pool.val spans.val KVv).length < Usize.max)
    (hxs : List.Forall₂ (ValueRep p.exprs.nodes.val heap) (oneRow pool.val spans.val KVv) xs)
    (hx51 : xs.length ≤ 2 ^ 51)
    (hrl : ∀ rl, c.prog.parseRows xs.length xs = some rl → rl.length ≤ 2 ^ 30)
    (hcap : ∀ rl, c.prog.parseRows xs.length xs = some rl → (KdReqs index rl).length < Usize.max)
    (hroom : heap.cells.val.length + Kd2OutGrowth c Φ index xs + 1 < Usize.max)
    (hlast : ∀ rl, c.prog.parseRows xs.length xs = some rl → ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2)
    (hsome : (keyedOut c Φ index xs).isSome)
    (hg : GatheredRep p.exprs.nodes.val heap g A rs any) (hA : Exact (Clo T) A)
    (hsz : A.size + 3 ≤ Usize.max) :
    eval.query.astep.lists.keyed_values_loop1 heap p a t r p1 a1 t1 r1 rr i place rho pool spans
      index g n inst_lens inst_pick true ⦃ x =>
      OuterPick heap (mkAt p a t r p1 a1 t1 r1 rr i place rho) pool spans index g n
        inst_lens inst_pick (oneKVs pool.val spans.val KVv).length x.1 x.2 ∧
      Grew p.exprs.nodes.val heap x.1 (Kd2OutGrowth c Φ index xs) ∧
      ∃ O, keyedOut c Φ index xs = some O ∧ ∃ C, GatheredRep p.exprs.nodes.val x.1 x.2 C rs true ∧
        Exact (Clo (Union T (· = O))) C ∧ C.size ≤ A.size + 1 ⦄ := by
  unfold eval.query.astep.lists.keyed_values_loop1
  set nodes := p.exprs.nodes.val with hnodes
  set Q : eval.heap.Heap × eval.query.astep.Gathered → Prop := fun y =>
    OuterPick heap (mkAt p a t r p1 a1 t1 r1 rr i place rho) pool spans index g n
        inst_lens inst_pick (oneKVs pool.val spans.val KVv).length y.1 y.2 ∧
      Grew nodes heap y.1 (Kd2OutGrowth c Φ index xs) ∧
      ∃ O, keyedOut c Φ index xs = some O ∧ ∃ C, GatheredRep nodes y.1 y.2 C rs true ∧
        Exact (Clo (Union T (· = O))) C ∧ C.size ≤ A.size + 1 with hQ
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.outcome.Place × eval.query.astep.Gathered ×
      alloc.vec.Vec Usize × Bool => if x.2.2.2.2 then 1 else 0)
    (inv := fun x => (x.2.2.2.2 = true ∧ heap = x.1 ∧ place = x.2.1 ∧ g = x.2.2.1 ∧
      inst_pick = x.2.2.2.1) ∨ (x.2.2.2.2 = false ∧ Q (x.1, x.2.2.1)))
  · rintro ⟨h0, q0, g0, ip0, b0⟩ hinv
    unfold eval.query.astep.lists.keyed_values_loop1.body
    rcases hinv with ⟨hb, hh, hq0, hg0, hk0⟩ | ⟨hb, hq⟩
    · simp only at hb hh hq0 hg0 hk0
      subst b0 h0 q0 g0 ip0
      simp only [↓reduceIte]
      have hipF : List.Forall₂ (fun (x : Usize) (s : alloc.vec.Vec Usize) => x.val < s.val.length)
          inst_pick.val spans.val := by
        rw [hip]
        exact f2_zero_lt_usize spans.val hsp1
      have hipv : inst_pick.val.map (·.val) = List.replicate spans.val.length 0 := by
        rw [hip]; simp
      have hcs : chosenOf (idsOf spans.val) (inst_pick.val.map (·.val)) = oneChosen spans.val := by
        rw [hipv]; rfl
      have htot0 : ((oneChosen spans.val).map (poolCount pool.val)).sum =
          (oneKVs pool.val spans.val KVv).length := by
        simp only [oneKVs, List.length_flatMap, List.length_map]
        congr 1
        exact List.map_congr_left (fun x _ => poolCount_keys pool.val x)
      refine spec_bind (QueryWorld.with_call (chosen_loop_spec p a t r p1 a1 t1 r1 rr i place rho pool spans n hn
        inst_pick hipF hsp KVv hKV (by rw [hcs, htot0]; omega))) ?_
      rintro ⟨chosen, key_values, key_lens⟩ ⟨chosenCall,⟨hch, hkv, hkl⟩⟩
      rw [hcs] at hch hkv hkl
      simp only at hch hkv hkl
      have hkvO : key_values.val = oneKVs pool.val spans.val KVv := hkv
      refine spec_bind (QueryWorld.with_call (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize
        (alloc.vec.Vec.len key_values) (by rfl))) ?_
      rintro key_pick ⟨keyCall,hkp,-⟩
      have hchl : chosen.val.length = spans.val.length := by
        have := congrArg List.length hch
        simp only [List.length_map, oneChosen_length] at this
        exact this
      have hmemc : ∀ c ∈ chosen.val, ∃ s ∈ spans.val, ∃ c' ∈ s.val, c'.val = c.val := by
        intro c hc
        exact oneChosen_mem hsp1 (by rw [← hch]; exact List.mem_map_of_mem hc)
      have hc' : ∀ c ∈ chosen.val, c.val < pool.val.length := by
        intro c hc
        obtain ⟨s, hs, c', hc', he⟩ := hmemc c hc
        rw [← he]; exact hsp s hs c' hc'
      have nested : ∀ v ∈ key_values.val, v.val.length = 1 ∧
          ∃ q, key_values_of (mkAt p a t r p1 a1 t1 r1 rr i place rho) q = ok v := by
        intro v hv
        rw [hkvO, oneKVs, List.mem_flatMap] at hv
        obtain ⟨x, hx, hv⟩ := hv
        obtain ⟨s, hs, c', hc', he⟩ := oneChosen_mem hsp1 hx
        have hcl := hsp s hs c' hc'
        rw [← he, poolKeys_eq hcl, List.mem_map] at hv
        obtain ⟨q, hq, rfl⟩ := hv
        exact ⟨hKV1 s hs c' hc' hcl q hq,q,hKV s hs c' hc' hcl q hq⟩
      have hkv1 : ∀ v ∈ key_values.val, v.val.length = 1 := fun v hv => (nested v hv).1
      have hkp' : key_pick.val.map (·.val) = List.replicate key_values.val.length 0 := by
        rw [hkp]; simp [alloc.vec.Vec.len]
      have hkl' : key_lens.val.map (·.val) = List.replicate key_values.val.length 1 := by
        have hkl2 : key_lens.val.map (·.val) = key_values.val.map (fun v => v.val.length) := by
          rw [hkl, hkv]
        rw [hkl2]
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp, ?_⟩
        intro b hb
        simp only [List.mem_map] at hb
        obtain ⟨v, hv, rfl⟩ := hb
        exact hkv1 v hv
      have htot : ((chosen.val.map (·.val)).map (poolCount pool.val)).sum =
          key_values.val.length := by
        rw [hch, htot0, hkvO]
      have hrow : asm ((chosen.val.map (·.val)).map (poolInst pool.val))
          ((chosen.val.map (·.val)).map (poolCount pool.val)) (idsOf key_values.val)
          (key_pick.val.map (·.val)) = oneRow pool.val spans.val KVv := by
        rw [hch, hkp', hkvO]; rfl
      refine spec_bind (kv_inner_spec hraise heap p a t r place pool index g n chosen key_values
        key_lens key_pick c Φ xs hpe hbig hΦ (by rw [hn, hchl]) hc' hkv1 hkp' hkl' htot
        (by rw [hchl, hkvO]; exact hroomR) (by rw [hrow]; exact hxs) hx51 hrl hcap hroom hlast
        hsome hg hA hsz) ?_
      rintro ⟨heap1, p4, g1⟩ ⟨innerPick,hgr, -, hrest⟩
      have hdm : lift (alloc.vec.Vec.deref_mut inst_pick) =
          ok (inst_pick.slice, fun s => ({ slice := s } : alloc.vec.Vec Usize)) := rfl
      simp only [hdm, bind_ok]
      have hil' : (alloc.vec.Vec.deref inst_lens).val.map (·.val) =
          List.replicate spans.val.length 1 := by rw [deref_val]; exact hil
      have hip' : inst_pick.slice.val.map (·.val) = List.replicate spans.val.length 0 := hipv
      refine spec_bind (QueryWorld.with_call (advance_ones inst_pick.slice (alloc.vec.Vec.deref inst_lens) hip' hil')) ?_
      rintro ⟨b1, s3⟩ ⟨advanced,hb1⟩
      simp only at hb1
      subst hb1
      show (ok (cont (heap1, p4, g1, ({ slice := s3 } : alloc.vec.Vec Usize), false)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      exact ⟨Or.inr ⟨by simp, ⟨chosen,key_values,key_lens,key_pick,s3,chosenCall,hchl,
        congrArg List.length hkvO,nested,hkl',keyCall,hkp',innerPick,advanced⟩, hgr, hrest⟩, by simp⟩
    · simp only at hb hq
      subst b0
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact hq
  · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`keyed_values` over one pick** (lines 812 to 873): spans of one choice each and key places of
one value each give one row, `oneRow`; its `keyed_out` outcome is joined into the gathered rep. -/
theorem keyed_values_one_spec (hraise : KdRaiseAllR) (heap : eval.heap.Heap)
    (at_ : eval.query.astep.lists.At) (pool : Slice eval.query.astep.lists.Choice)
    (spans : Slice (alloc.vec.Vec Usize)) (index : Bool) (g : eval.query.astep.Gathered)
    (c : Ctx) (Φ : Ir.Frame) (xs : List Value) {A : ARep} {rs : List Place} {any : Bool}
    {T : Outcome → Prop} (KVv : eval.outcome.Place → alloc.vec.Vec Usize)
    (hpe : PureEnvR at_.ctx heap c) (hbig : 2 ^ 60 ≤ Usize.max)
    (hΦ : FrameRep at_.ctx.program.exprs.nodes.val heap at_.place.frame.val Φ)
    (hsp1 : ∀ s ∈ spans.val, s.val.length = 1)
    (hsp : ∀ s ∈ spans.val, ∀ c ∈ s.val, c.val < pool.val.length)
    (hKV : ∀ s ∈ spans.val, ∀ c ∈ s.val, ∀ (hc : c.val < pool.val.length),
      ∀ q ∈ pool.val[c.val].keys.val, eval.query.astep.lists.key_values_of at_ q = ok (KVv q))
    (hKV1 : ∀ s ∈ spans.val, ∀ c ∈ s.val, ∀ (hc : c.val < pool.val.length),
      ∀ q ∈ pool.val[c.val].keys.val, (KVv q).val.length = 1)
    (hroomR : spans.val.length + (oneKVs pool.val spans.val KVv).length < Usize.max)
    (hxs : List.Forall₂ (ValueRep at_.ctx.program.exprs.nodes.val heap)
      (oneRow pool.val spans.val KVv) xs)
    (hx51 : xs.length ≤ 2 ^ 51)
    (hrl : ∀ rl, c.prog.parseRows xs.length xs = some rl → rl.length ≤ 2 ^ 30)
    (hcap : ∀ rl, c.prog.parseRows xs.length xs = some rl → (KdReqs index rl).length < Usize.max)
    (hroom : heap.cells.val.length + Kd2OutGrowth c Φ index xs + 1 < Usize.max)
    (hlast : ∀ rl, c.prog.parseRows xs.length xs = some rl → ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2)
    (hsome : (keyedOut c Φ index xs).isSome)
    (hg : GatheredRep at_.ctx.program.exprs.nodes.val heap g A rs any) (hA : Exact (Clo T) A)
    (hsz : A.size + 3 ≤ Usize.max) :
    eval.query.astep.lists.keyed_values heap at_ pool spans index g ⦃ x =>
      ProductData heap at_ pool spans index g (oneKVs pool.val spans.val KVv).length x.1 x.2 ∧
      Grew at_.ctx.program.exprs.nodes.val heap x.1 (Kd2OutGrowth c Φ index xs) ∧
      ∃ O, keyedOut c Φ index xs = some O ∧
        ∃ C, GatheredRep at_.ctx.program.exprs.nodes.val x.1 x.2 C rs true ∧
          Exact (Clo (Union T (· = O))) C ∧ C.size ≤ A.size + 1 ⦄ := by
  obtain ⟨⟨p, a, t, r⟩, ⟨⟨p1, a1, t1, r1⟩, rr, i⟩, place, rho⟩ := at_
  unfold eval.query.astep.lists.keyed_values
  simp only
  refine spec_bind (QueryWorld.with_call (inst_lens_spec spans (Slice.len spans) (by simp))) ?_
  intro inst_lens ⟨lensCall,hil⟩
  have hil' : inst_lens.val.map (·.val) = List.replicate spans.val.length 1 := by
    rw [hil]
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [List.mem_map] at hb
    obtain ⟨v, hv, rfl⟩ := hb
    exact hsp1 v hv
  refine spec_bind (QueryWorld.with_call (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize (Slice.len spans)
    (by rfl))) ?_
  rintro inst_pick ⟨pickCall,hip,-⟩
  refine spec_mono (kv_outer_spec hraise heap p a t r p1 a1 t1 r1 rr i place rho pool spans index g
    (Slice.len spans) inst_lens inst_pick c Φ xs KVv hpe hbig hΦ (by simp) hil'
    (by rw [hip]; simp) hsp1 hsp hKV hKV1 hroomR hxs hx51 hrl hcap hroom hlast hsome hg hA hsz) ?_
  rintro x ⟨path,rest⟩
  exact ⟨⟨inst_lens,inst_pick,lensCall,hil',pickCall,by rw [hip]; simp,path⟩,rest⟩

end Lemma.Link.QueryLists
