module

public import Proofs.Query.RustLists2KeyedPost
public import Proofs.Query.RustLists1ErrRead
public import Proofs.ProgressKeyed
public import Proofs.Fails

/-! **`keyedErrPost_holds`**, the premise `KeyedErrPost` of
`astep_keyed_spec`: an error of `keyed` is `AStepErrPost`. The place of the error is read by a
step of `unique` or `index` (`Step.uniqueNone`/`indexNone` when the list place is not given;
`Step.unique`/`Step.index` over all the elements of the pinned list otherwise) under a memo of the
world (`worldMemo`), after places that each have an outcome of the world: each place the step reads
is a read after outcomes of the world (`ReadsAfter`), so `AStepReadIf` gives it one. The run of the
keys over every element needs every element that may be forced to be forced to an outcome with no
value or to an instance with key places (`KeyedTyped`, from typing). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Ir.Decide
open Lemma.Link.QuerySearch Lemma.Link.QueryAStep Lemma.Ir.OutcomeReach Lemma.Ir.Demand
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Classical

/-- An outcome an element of `unique` or `index` may be forced to in a run of `Keys`: one with no
value, or an instance whose definition has key places. -/
def KeyFit (w : World) (o : Outcome) : Prop :=
  o.NoValue ∨ ∃ j qs, o = .val (.inst j) ∧ keyPlaces w.ctx.prog j = some qs

/-- **Typing of the elements of `unique` and `index`**: an element of a list of the list place that
may be forced may be forced to an outcome that fits (`KeyFit`). -/
def KeyedTyped (w : World) (Φ : Ir.Frame) (l : Expr) : Prop :=
  ∀ v ts, MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts → ∀ t ∈ ts,
    (∃ o, ForceOut w t o) → ∃ o, ForceOut w t o ∧ KeyFit w o

section Memo

variable {w : World}

/-- A memo of the world: at each place an outcome the place may have, one that fits when there is
one, a `present` violation when the place has none. -/
noncomputable def worldMemo (w : World) : Memo := fun r =>
  some (if h : ∃ o, MayOut w r o ∧ KeyFit w o then h.choose
    else if h' : ∃ o, MayOut w r o then h'.choose else presentOut)

/-- A memo that is total and, at each place, gives an outcome the place may have, or one with no
value when the place has none. -/
def GoodMemo (w : World) (M : Memo) : Prop :=
  (∀ r, ∃ o, M r = some o) ∧
    ∀ r o, M r = some o → MayOut w r o ∨ (o.NoValue ∧ ∀ x, ¬ MayOut w r x)

theorem worldMemo_good : GoodMemo w (worldMemo w) := by
  refine ⟨fun r => ⟨_, rfl⟩, fun r o h => ?_⟩
  simp only [worldMemo, Option.some.injEq] at h
  subst h
  by_cases hf : ∃ o, MayOut w r o ∧ KeyFit w o
  · simp only [hf, ↓reduceDIte]
    exact Or.inl hf.choose_spec.1
  · by_cases hx : ∃ o, MayOut w r o
    · simp only [hf, hx, ↓reduceDIte]
      exact Or.inl hx.choose_spec
    · simp only [hf, hx, ↓reduceDIte]
      exact Or.inr ⟨present_noValue presentOut_has, fun x hm => hx ⟨x, hm⟩⟩

/-- What the memo of the world gives fits when the place has an outcome that fits as soon as it
has one. -/
theorem worldMemo_fit {r : Place} {o : Outcome}
    (h : (∃ y, MayOut w r y) → ∃ y, MayOut w r y ∧ KeyFit w y) (hM : worldMemo w r = some o) :
    KeyFit w o := by
  simp only [worldMemo, Option.some.injEq] at hM
  subst hM
  by_cases hf : ∃ o, MayOut w r o ∧ KeyFit w o
  · simp only [hf, ↓reduceDIte]
    exact hf.choose_spec.2
  · by_cases hx : ∃ o, MayOut w r o
    · exact (hf (h hx)).elim
    · simp only [hf, hx, ↓reduceDIte]
      exact Or.inl (present_noValue presentOut_has)

/-- The memo of the world with the outcome `o` at the places of the element `t`. -/
noncomputable def atMemo (w : World) (t : Thunk) (o : Outcome) : Memo := fun r =>
  if r ∈ t.reads then some o else worldMemo w r

theorem atMemo_good {t : Thunk} {o : Outcome} (h : ∀ r ∈ t.reads, MayOut w r o) :
    GoodMemo w (atMemo w t o) := by
  refine ⟨fun r => ?_, fun r o' hr => ?_⟩
  · unfold atMemo
    split
    · exact ⟨_, rfl⟩
    · exact worldMemo_good.1 r
  · unfold atMemo at hr
    split at hr
    · rename_i hm
      cases hr
      exact Or.inl (h r hm)
    · exact worldMemo_good.2 r o' hr

theorem GoodMemo.may {M : Memo} (hG : GoodMemo w M) {r : Place} {o : Outcome}
    (hM : M r = some o) (hx : ∃ x, MayOut w r x) : MayOut w r o := by
  rcases hG.2 r o hM with h | ⟨-, hn⟩
  · exact h
  · obtain ⟨x, hx⟩ := hx
    exact (hn x hx).elim

/-- An element is forced under a total memo. -/
theorem forces_of_total {M : Memo} (hT : ∀ r, ∃ o, M r = some o) (t : Thunk) :
    ∃ o, Forces M t t.reads o := by
  cases t with
  | ready u => exact ⟨_, .ready⟩
  | pending e Ψ =>
    obtain ⟨o, ho⟩ := hT ⟨Ψ, e⟩
    exact ⟨o, .pending ho⟩

theorem forces_det {M : Memo} {t : Thunk} {rt rt' : List Place} {o o' : Outcome}
    (h : Forces M t rt o) (h' : Forces M t rt' o') : o = o' := by
  cases h with
  | ready => cases h'; rfl
  | pending hm =>
    cases h' with
    | pending hm' =>
      rw [hm] at hm'
      exact Option.some.inj hm'

/-- Under the memo of the world, every element that may be forced to an outcome that fits is forced
to one. -/
theorem worldMemo_forces_fit {ts : List Thunk}
    (hT : ∀ t ∈ ts, (∃ o, ForceOut w t o) → ∃ o, ForceOut w t o ∧ KeyFit w o) :
    ∀ t ∈ ts, ∀ o, Forces (worldMemo w) t t.reads o → KeyFit w o := by
  intro t ht o hf
  cases hf with
  | ready =>
    obtain ⟨o', hf', hfit⟩ := hT _ ht ⟨_, .ready⟩
    cases hf'
    exact hfit
  | pending hm =>
    refine worldMemo_fit (fun ⟨y, hy⟩ => ?_) hm
    obtain ⟨o', hf', hfit⟩ := hT _ ht ⟨_, .pending hy⟩
    cases hf' with
    | pending h' => exact ⟨o', h', hfit⟩

/-- Under the memo of the world with a fitting outcome at the places of one element, every element
is forced to an outcome that fits. -/
theorem atMemo_forces_fit {ts : List Thunk} {t : Thunk} {o₀ : Outcome}
    (hW : ∀ t ∈ ts, ∀ o, Forces (worldMemo w) t t.reads o → KeyFit w o) (h₀ : KeyFit w o₀) :
    ∀ t' ∈ ts, ∀ o, Forces (atMemo w t o₀) t' t'.reads o → KeyFit w o := by
  intro t' ht' o hf
  cases hf with
  | ready => exact hW _ ht' _ .ready
  | pending hm =>
    unfold atMemo at hm
    split at hm
    · cases hm
      exact h₀
    · exact hW _ ht' _ (.pending hm)

end Memo

section Run

variable {w : World}

/-- **A run of `Keys` under a total memo**, over elements each forced to an outcome that fits: it
reads every place of every element, and the key places of the instance each element is forced
to. -/
theorem keys_of_fit {M : Memo} (hT : ∀ r, ∃ o, M r = some o) :
    ∀ (ts : List Thunk), (∀ t ∈ ts, ∀ o, Forces M t t.reads o → KeyFit w o) →
    ∃ rs os, Keys w.ctx M ts rs os ∧ (∀ t ∈ ts, ∀ r ∈ t.reads, r ∈ rs) ∧
      ∀ t ∈ ts, ∀ j qs, Forces M t t.reads (.val (.inst j)) → keyPlaces w.ctx.prog j = some qs →
        ∀ r ∈ qs, r ∈ rs
  | [], _ => ⟨[], [], .nil, by simp, by simp⟩
  | t :: ts, hfit => by
    obtain ⟨rr, os, hK, hR1, hR2⟩ :=
      keys_of_fit hT ts fun t' ht' => hfit t' (List.mem_cons_of_mem _ ht')
    obtain ⟨o, hf⟩ := forces_of_total hT t
    cases o with
    | violation S hS =>
      refine ⟨t.reads ++ rr, _, .none hf (fun u h => by cases h) hK, ?_, ?_⟩
      · intro t' ht' r hr
        rcases List.mem_cons.mp ht' with rfl | ht'
        · exact List.mem_append_left _ hr
        · exact List.mem_append_right _ (hR1 t' ht' r hr)
      · intro t' ht' j qs hf' hq r hr
        rcases List.mem_cons.mp ht' with rfl | ht'
        · cases forces_det hf hf'
        · exact List.mem_append_right _ (hR2 t' ht' j qs hf' hq r hr)
    | val u =>
      obtain hn | ⟨j, qs, hu, hq⟩ := hfit t List.mem_cons_self _ hf
      · exact (hn u rfl).elim
      cases hu
      obtain ⟨oks, hk⟩ := gets_exists (M := M) (ps := qs) fun p _ => hT p
      refine ⟨t.reads ++ qs ++ rr, _, .cons hf hq hk hK, ?_, ?_⟩
      · intro t' ht' r hr
        rcases List.mem_cons.mp ht' with rfl | ht'
        · exact List.mem_append_left _ (List.mem_append_left _ hr)
        · exact List.mem_append_right _ (hR1 t' ht' r hr)
      · intro t' ht' j' qs' hf' hq' r hr
        rcases List.mem_cons.mp ht' with rfl | ht'
        · have he := forces_det hf hf'
          simp only [Outcome.val.injEq, Value.inst.injEq] at he
          subst he
          rw [hq] at hq'
          cases hq'
          exact List.mem_append_left _ (List.mem_append_right _ hr)
        · exact List.mem_append_right _ (hR2 t' ht' j' qs' hf' hq' r hr)

/-- The values `Keys` reads, when all are values: the flat rows, each of the length of the key of
its instance. -/
theorem keys_flat {c : Ctx} {M : Memo} : ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome},
    Keys c M ts rs os → ∀ vs : List Value, os = vs.map .val →
      ∃ rows : List (Instance × List Value), vs = FKeyed.flat rows ∧
        ∀ r ∈ rows, c.prog.keyLen r.1.definition = some r.2.length
  | _, _, _, .nil, vs, h => by
    cases vs with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons => simp at h
  | _, _, _, .cons (j := j) (ps := ps) (oks := oks) _ hp hk hr, vs, h => by
    cases vs with
    | nil => simp at h
    | cons v0 vs =>
      simp only [List.map_cons, List.cons.injEq, Outcome.val.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨a, b', rfl, ha, hb⟩ := List.map_eq_append_iff.mp h.symm
      obtain ⟨rows, rfl, hrows⟩ := keys_flat hr b' hb.symm
      refine ⟨(j, a) :: rows, by simp [FKeyed.flat], fun r hr' => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · rw [keyLen_of hp, ← gets_len hk, ← ha, List.length_map]
      · exact hrows r hr'
  | _, _, _, .none _ hn hr, vs, h => by
    cases vs with
    | nil => simp at h
    | cons v0 vs =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact (hn v0 h.1).elim

/-- **`keyedOut` has an outcome on every run of `Keys`**: the rows parse. -/
theorem keys_strict_some {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (hK : Keys c M ts rs os) (Φ : Ir.Frame) (b : Bool) :
    ∃ o, strict os (keyedOut c Φ b) = some o := by
  apply strict_exists
  intro vs hm
  obtain ⟨rows, rfl, hl⟩ := keys_flat hK vs (mapM_value_eq hm)
  exact ProgressKeyed.keyedOut_isSome (FKeyed.parseRows_flat _ rows _ (FKeyed.length_flat rows) hl)

variable {Φ : Ir.Frame} {x l : Expr} {b : Bool} {v : Value} {ts : List Thunk}

/-- **A place a step of `unique` or `index` under a good memo reads** is read after places that each
have an outcome of the world, when every place read after outcomes of the world has one: every
place the step reads has one, by induction on its position. -/
theorem keyed_readIf (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    {M : Memo} {rs : List Place} {o : Outcome} (hG : GoodMemo w M)
    (hS : Step w.ctx M ⟨Φ, x⟩ rs o) {σ : Place} (hσ : σ ∈ rs) : AStepReadIf w ⟨Φ, x⟩ σ := by
  intro H
  have hne : ¬ (⟨Φ, x⟩ : Place).IsElement := keyed_notElement (keyed_hx hxb)
  have hcE : ∀ l' b', (⟨Φ, x⟩ : Place).expr.bodyOp? = some (l', b') →
      ¬ w.Changes ⟨(⟨Φ, x⟩ : Place).frame, l'⟩ := by
    intro l' b' hb
    rcases hxb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Expr.bodyOp?] at hb
  have hC : ∀ (n : Nat) (r : Place), rs[n]? = some r → ∃ y, MayOut w r y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro r hr
      exact H r ⟨hne, hcE, M, rs, o, n, hS, hr, fun j hj r' o' hr' hM =>
        hG.may hM (ih j hj r' hr')⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hσ
  exact ⟨M, rs, o, k, hS, hk, fun j _ r o' hr hM => hG.may hM (hC j r hr)⟩

/-- **The step of `unique` or `index` over the pinned list** under a good memo: it reads the list
place, every place of every element, and the key places of the instance each element is forced
to. -/
theorem keyed_step_good (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    {M : Memo} (hG : GoodMemo w M) (hfit : ∀ t ∈ ts, ∀ o, Forces M t t.reads o → KeyFit w o) :
    ∃ rs o, Step w.ctx M ⟨Φ, x⟩ rs o ∧ (∀ t ∈ ts, ∀ r ∈ t.reads, r ∈ rs) ∧
      ∀ t ∈ ts, ∀ j qs, Forces M t t.reads (.val (.inst j)) → keyPlaces w.ctx.prog j = some qs →
        ∀ r ∈ qs, r ∈ rs := by
  obtain ⟨rk, os, hK, hR1, hR2⟩ := keys_of_fit hG.1 ts hfit
  obtain ⟨y, hy⟩ := hG.1 ⟨Φ, l⟩
  have hl : M ⟨Φ, l⟩ = some (.val v) := by
    rw [hy, (hpin y).mp (hG.may hy ⟨_, (hpin _).mpr rfl⟩)]
  obtain ⟨o, ho⟩ := keys_strict_some hK Φ b
  refine ⟨⟨Φ, l⟩ :: rk, o, ?_, fun t ht r hr => List.mem_cons_of_mem _ (hR1 t ht r hr),
    fun t ht j qs hf hq r hr => List.mem_cons_of_mem _ (hR2 t ht j qs hf hq r hr)⟩
  rcases hxb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .unique hl hv hK ho
  · exact .index hl hv hK ho

end Run

/-- **`KeyedErr` is an `AStepErrPost`**: the list place not given is read first by
`uniqueNone`/`indexNone`; an element place not given, or a key place not given of an instance an
element may be, is read by a step over all the elements. -/
theorem keyedErr_errPost {w : World} {nodes : List ir.program.Node} {heap' : eval.heap.Heap}
    {ps : List Place} {R : Place → ARec} {Φ : Ir.Frame} {x l : Expr} {b : Bool}
    {more : alloc.vec.Vec eval.outcome.Place} {q : eval.outcome.Place}
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hT : KeyedTyped w Φ l)
    (h : KeyedErr nodes heap' w ps R Φ l q) : AStepErrPost nodes w ⟨Φ, x⟩ heap' more more q := by
  have hne : ¬ (⟨Φ, x⟩ : Place).IsElement := keyed_notElement (keyed_hx hxb)
  have hcE : ∀ l' b', (⟨Φ, x⟩ : Place).expr.bodyOp? = some (l', b') →
      ¬ w.Changes ⟨(⟨Φ, x⟩ : Place).frame, l'⟩ := by
    intro l' b' hb
    rcases hxb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Expr.bodyOp?] at hb
  rcases h with ⟨hq, -⟩ | ⟨-, v, ts, hpin, hv, i, t, hti, -, -, he⟩
  · exact errPost_one hq (Or.inr ⟨hne, hcE, fun _ => ⟨fun _ => some presentOut, [⟨Φ, l⟩],
      presentOut, 0, step_none (keyed_listOf (keyed_hx hxb)) rfl (present_noValue presentOut_has),
      rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩)
  · have hW := worldMemo_forces_fit (hT v ts ((hpin _).mpr rfl) hv)
    have ht : t ∈ ts := List.mem_of_getElem? hti
    rcases he with ⟨ρ, hρ, hq, -⟩ | ⟨hg, u, hu, j, qs, d, σ, rfl, hkp, hd, hq, -, -⟩
    · obtain ⟨rs, o, hS, hR1, -⟩ := keyed_step_good hxb hpin hv worldMemo_good hW
      exact errPost_one hq (Or.inr ⟨hne, hcE, keyed_readIf hxb worldMemo_good hS (hR1 t ht ρ hρ)⟩)
    · have hσ := List.mem_of_getElem? hd
      have hm : ∀ r ∈ t.reads, MayOut w r (.val (.inst j)) := by
        intro r hr
        cases t with
        | ready u' => simp [Thunk.reads] at hr
        | pending e Ψ =>
          simp only [Thunk.reads, List.mem_singleton] at hr
          subst hr
          have hρ : (⟨Ψ, e⟩ : Place) ∈ ps := hg _ (List.mem_singleton_self _)
          simp only [elemVals, hideR_of_mem hρ, List.mem_map, Value.inst.injEq] at hu
          obtain ⟨j', hj', rfl⟩ := hu
          exact ((hA _ hρ).insts j').mpr hj'
      have hG := atMemo_good hm
      have hf : Forces (atMemo w t (.val (.inst j))) t t.reads (.val (.inst j)) := by
        cases t with
        | ready u' =>
          simp only [elemVals, List.mem_singleton] at hu
          subst hu
          exact .ready
        | pending e Ψ => exact .pending (by simp [atMemo, Thunk.reads])
      obtain ⟨rs, o, hS, -, hR2⟩ := keyed_step_good hxb hpin hv hG (atMemo_forces_fit hW (Or.inr ⟨j, qs, rfl, hkp⟩))
      exact errPost_one hq (Or.inr ⟨hne, hcE, keyed_readIf hxb hG hS (hR2 t ht j qs hf hkp σ hσ)⟩)

/-- **`KeyedErrPost`** (premise of `astep_keyed_spec`) at `unique l` and `index l`. -/
theorem keyedErrPost_holds (hraise : KdRaiseAllR) {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {lI : Usize} {Φ : Ir.Frame} {x l : Expr} {b : Bool}
    {more : alloc.vec.Vec eval.outcome.Place}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R)
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (K : KeyedScan w ps R Φ l (KeyScanRoom w.ctx.prog heap (repOf (hideR ps R)))) (hT : KeyedTyped w Φ l) :
    KeyedErrPost ctx heap limit rr place lI more w ⟨Φ, x⟩ := by
  unfold KeyedErrPost
  refine spec_mono (keyed_spec hraise E.hW (astepEnv_pureEnvR E) E.hn E.hrr E.hA E.hg E.hsz hxb
    hp.1 hp.2 hl K) ?_
  rintro ⟨res, heap'⟩ ⟨-, -, -, herr, -⟩ q hq
  exact keyedErr_errPost hxb E.hA hT (herr q hq)

end Lemma.Link.QueryLists
