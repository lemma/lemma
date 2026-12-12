module
public import Proofs.Query.RustWorldEnsure5

/-! Part C9a of goal 5, continued: a turn of the loop of `World::ensure`, as the generated code has
it, keeps the invariant `EnsInv` and lowers the measure, or ends with the entry finished. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Flags and finished places after the pushes -/

/-- The flags of the top set, padded: the top and those of `W` wait. -/
theorem flags_pad {W X : List Bool} {t k : Nat} (ht : t < W.length)
    (hX : X = W.set t true ++ List.replicate k false) (i : Nat) :
    X[i]? = some true ↔ (i = t ∨ W[i]? = some true) := by
  subst hX
  by_cases hil : i < W.length
  · rw [List.getElem?_append_left (by rw [List.length_set]; exact hil), waiting_set ht]
    by_cases hi : i = t
    · simp [hi]
    · simp [hi]
  · rw [List.getElem?_append_right (by rw [List.length_set]; omega)]
    have h1 : W[i]? = none := List.getElem?_eq_none (by omega)
    have h2 : i ≠ t := by omega
    simp [List.getElem?_replicate, h1, h2]

/-- A place not finished stays not finished when the flags are padded with `false`. -/
theorem notFin_pad {Wy Wf : eval.query.world.World} {psy psf : List Place} {σ : Place}
    (hu : Unfin Wy psy σ) (hlen : Wy.finished.val.length = psy.length) (hp : psy <+: psf)
    {k : Nat} (hf : Wf.finished.val = Wy.finished.val ++ List.replicate k false) :
    ¬ IsFin Wf psf σ := by
  rintro ⟨i, hi, hfi⟩
  rw [hf] at hfi
  by_cases hil : i < psy.length
  · have e := (getElem?_of_prefix hp (List.getElem?_eq_getElem hil)).symm.trans hi
    have hpi : psy[i]? = some σ := (List.getElem?_eq_getElem hil).trans e
    rw [List.getElem?_append_left (by omega), hu i hpi] at hfi
    cases hfi
  · rw [List.getElem?_append_right (by omega)] at hfi
    simp [List.getElem?_replicate] at hfi

/-- What the loop of pushes and the last `push_need` keep of the world they start from. -/
theorem push_facts {W1 W' Wf : eval.query.world.World} {k : Nat} (hg : Grown W1 W')
    (hr : W'.renamer = W1.renamer)
    (hfin : ∃ kk, W'.finished.val = W1.finished.val ++ List.replicate kk false)
    (hpad : Padded W' Wf k) :
    Wf.ctx = W1.ctx ∧ Wf.wanted = W1.wanted ∧ Wf.reached = W1.reached ∧
      Wf.renamer = W1.renamer ∧ W1.canon.val <+: Wf.canon.val ∧
      (∃ kk, Wf.finished.val = W1.finished.val ++ List.replicate kk false) ∧
      (∃ kk, Wf.waiting.val = W1.waiting.val ++ List.replicate kk false) := by
  obtain ⟨t, c, s, f, wt, a, r, rfl, hc, -, -, ⟨kw, hkw⟩, -, -⟩ := hg
  obtain ⟨t', c', s', f', wt', a', rfl, hc', -, hf', hwt', -⟩ := hpad
  obtain ⟨kk, hkk⟩ := hfin
  have e1 : f.val = W1.finished.val ++ List.replicate kk false := hkk
  have e2 : f'.val = f.val ++ List.replicate k false := hf'
  have e3 : wt.val = W1.waiting.val ++ List.replicate kw false := hkw
  have e4 : wt'.val = wt.val ++ List.replicate k false := hwt'
  have e5 : c'.val = c.val ++ List.replicate k none := hc'
  refine ⟨rfl, rfl, rfl, hr, ?_, ⟨kk + k, ?_⟩, ⟨kw + k, ?_⟩⟩
  · show W1.canon.val <+: c'.val
    rw [e5]
    exact hc.trans (List.prefix_append _ _)
  · show f'.val = _
    rw [e2, e1, List.append_assoc, List.replicate_add]
  · show wt'.val = _
    rw [e4, e3, List.append_assoc, List.replicate_add]

/-- A decision of a prefix stays. -/
theorem canon_of_prefix {c c' : List (Option Usize)} (h : c <+: c') (i : Nat) (j : Usize)
    (hi : c[i]? = some (some j)) : c'[i]? = some (some j) := getElem?_of_prefix h hi

/-- A finished flag of a padded list stays. -/
theorem fin_of_pad {f f' : List Bool} {k : Nat} (h : f' = f ++ List.replicate k false) (i : Nat)
    (hi : f[i]? = some true) : f'[i]? = some true := by
  rw [h]
  exact getElem?_of_prefix (List.prefix_append _ _) hi

/-- A call that returns `x` meets the post `= x`. -/
theorem ok_spec_eq {α : Type} {x : α} {m : Result α} (h : m = ok x) : m ⦃ r => r = x ⦄ := by
  rw [h]
  exact (spec_ok _).mpr rfl

/-! ## The invariant of the loop -/

/-- **The invariant of the loop of `ensure`** at the state `x` (world, heap, stack) and the measure
`m`: `EInv` for some ghost data, the entry `id0` at the bottom of the stack or finished. -/
def EnsInv (nodes : List ir.program.Node) (w : World) (A : Annotations) (wid : Bool)
    (G : List Key → Prop) (Ask : List Key → Place → Prop) (D : Finset Place) (π : Place)
    (Rm : ERoom) (W0 : eval.query.world.World) (heap1 : eval.heap.Heap) (ps1 : List Place)
    (T1 : List Key) (a0 : Nat) (id0 : Usize)
    (x : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec Usize) (m : Nat × Nat × Nat) :
    Prop :=
  ∃ (st : List Usize) (ps : List Place) (T : List Key) (aw : Nat → Nat) (e : Nat),
    x.2.2.val = st ∧ EInv nodes w A wid G Ask D π Rm W0 heap1 ps1 T1 a0 x.1 x.2.1 st ps T aw e ∧
    (st.head? = some id0 ∨ (st = [] ∧ x.1.finished.val[id0.val]? = some true)) ∧
    emeas D W0 x.1 ps aw st = m

section Turn

variable {nodes : List ir.program.Node} {wid : Bool} {gc : Nat → Nat} {G : List Key → Prop}
  {Ask : List Key → Place → Prop} {D : Finset Place} {π : Place} {W0 : eval.query.world.World}
  {heap1 : eval.heap.Heap} {ps1 : List Place} {T1 : List Key} {a0 Q0 : Nat} {id0 : Usize}

/-- The bottom of the stack after the top is popped: the entry, or the entry finished. -/
theorem bot_pop {st : List Usize} {t : Usize} {f : List Bool} {P : Prop}
    (hbot : (st ++ [t]).head? = some id0 ∨ (st ++ [t] = [] ∧ P))
    (hfin : f[t.val]? = some true) : st.head? = some id0 ∨ (st = [] ∧ f[id0.val]? = some true) := by
  rcases hbot with h | ⟨h, -⟩
  · cases st with
    | nil =>
      simp at h
      subst h
      exact Or.inr ⟨rfl, hfin⟩
    | cons a st => exact Or.inl (by simpa using h)
  · simp at h

/-- **A turn of the loop of `ensure`.** -/
theorem ensure_body_spec (hn : WfExprs nodes) (E : Demand.Env w A L) (hgc : Monotone gc)
    (h64 : Usize.max = 2 ^ 64 - 1)
    (hC : ComputeSpec nodes W0.ctx w A wid gc G (CompP w A Ask π))
    (hwalk : WalkSpec nodes W0.ctx w wid ensG) (hsite : SiteSpec nodes W0.ctx w)
    (hAskP : ∀ T T' σ, T <+: T' → Ask T σ → Ask T' σ) (hS : AskSteps w A G Ask)
    (hD : ∀ T σ, G T → OnStack w Ask T σ → σ ∈ D)
    (hM : ∀ T ρ, G T → Ask T ρ →
      ∃ H : List Key → Prop, CanonModel w wid H ρ ∧ H T ∧ ∀ T', H T' → G T')
    (hroom : (ensH gc)^[ensN D.card] Q0 + 3 ≤ Usize.max)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {stack : alloc.vec.Vec Usize}
    {m : Nat × Nat × Nat}
    (hx : EnsInv nodes w A wid G Ask D π (loadRm gc Q0) W0 heap1 ps1 T1 a0 id0 (W, heap, stack) m) :
    eval.query.world.World.ensure_loop0.body W heap stack ⦃ y =>
      match y with
      | .done z => ∃ (W' : eval.query.world.World) (heap' : eval.heap.Heap) (ps : List Place)
          (T : List Key) (aw : Nat → Nat) (e : Nat), z = tup W' heap' ∧
          EInv nodes w A wid G Ask D π (loadRm gc Q0) W0 heap1 ps1 T1 a0 W' heap' [] ps T aw e ∧
          W'.finished.val[id0.val]? = some true
      | .cont x' => ∃ m', EnsInv nodes w A wid G Ask D π (loadRm gc Q0) W0 heap1 ps1 T1 a0 id0 x' m' ∧
          Lex3 m' m ⦄ := by
  obtain ⟨st, ps, T, aw, e, hst, I, hbot, rfl⟩ := hx
  dsimp only at hst I hbot
  unfold eval.query.world.World.ensure_loop0.body
  rcases List.eq_nil_or_concat st with rfl | ⟨st0, t, rfl⟩
  · -- the stack is empty: the entry is finished
    have hb : alloc.vec.Vec.is_empty stack = ok true := by
      simp [alloc.vec.Vec.is_empty, hst]
    rw [hb, bind_ok]
    simp only [↓reduceIte, spec_ok]
    rcases hbot with h | ⟨-, hf⟩
    · simp at h
    · exact ⟨W, heap, ps, T, aw, e, rfl, I, hf⟩
  · simp only [List.concat_eq_append] at hst I hbot
    have hlen : stack.val.length = st0.length + 1 := by rw [hst]; simp
    have hb : alloc.vec.Vec.is_empty stack = ok false := by
      simp [alloc.vec.Vec.is_empty, hlen]
    rw [hb, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len stack) (y := 1#usize)
      (by simp [alloc.vec.Vec.len, hlen])
    rw [hi, bind_ok]
    have hiv' : i.val = st0.length := by simp [alloc.vec.Vec.len, hlen] at hiv; omega
    have hti : stack.val[i.val]? = some t := by rw [hst, hiv']; simp
    rw [vec_index_ok hti, bind_ok]
    have het : Entry w A Ask W ps T π t.val := I.entries t (by simp)
    obtain ⟨ρ, hρ, hρπ, -⟩ := het
    have htl : t.val < ps.length := (List.getElem?_eq_some_iff.mp hρ).1
    obtain ⟨b0, hb0⟩ : ∃ b, W.waiting.val[t.val]? = some b :=
      ⟨_, List.getElem?_eq_getElem (by rw [I.rep.waitingLen]; exact htl)⟩
    step with index_mut_usize_spec' hb0 as ⟨q0, hq0⟩
    subst hq0
    have hwtl : t.val < W.waiting.val.length := by rw [I.rep.waitingLen]; exact htl
    have hftl : t.val < W.finished.val.length := by rw [I.rep.finishedLen]; exact htl
    obtain ⟨fb, hfb⟩ : ∃ b, W.finished.val[t.val]? = some b := ⟨_, List.getElem?_eq_getElem hftl⟩
    have hv0v : (W.waiting.set t true).val = W.waiting.val.set t.val true := by simp
    have hrsz : ∀ v : alloc.vec.Vec Usize, v.val = stack.val →
        alloc.vec.Vec.resize core.clone.CloneUsize v i 0#usize ⦃ s => s.val = st0 ⦄ := by
      intro v hv
      refine spec_mono (alloc.vec.Vec.resize_spec _ v i 0#usize rfl) fun s hs => ?_
      rw [hs, hv, hst, hiv', resize_take _ _ _ (by simp)]
      simp
    cases fb
    · -- the top is not finished: `advance`
      have hE : e + 1 ≤ ensN D.card := top_room hD I hfb
      have hIL : load W heap ps + (st0 ++ [t]).length + T.length + W.reached.entries.val.length ≤
          (ensH gc)^[e] Q0 := I.room
      simp only [List.length_append, List.length_singleton] at hIL
      have hHX : ensH gc ((ensH gc)^[e] Q0) ≤ (ensH gc)^[ensN D.card] Q0 := by
        rw [← Function.iterate_succ_apply' (ensH gc) e Q0]
        exact iterate_le_iterate (grows_ensH hgc) hE Q0
      have hBX : advB ensG gc (load W heap ps) ≤ advB ensG gc ((ensH gc)^[e] Q0) :=
        advB_mono grows_ensG hgc (by omega)
      have hHe : ensH gc ((ensH gc)^[e] Q0) =
          (ensH gc)^[e] Q0 + 4 * advB ensG gc ((ensH gc)^[e] Q0) + 2 := rfl
      have hLB := advB_ge (gc := gc) grows_ensG (load W heap ps)
      have hwait : WaitLe w A { W with waiting := W.waiting.set t true } ps ρ := by
        intro j σ hj hσ
        change (W.waiting.set t true).val[j]? = some true at hj
        rw [hv0v, waiting_set hwtl] at hj
        by_cases hjt : j = t.val
        · subst hjt; rw [hρ] at hσ; cases hσ; exact le_rfl
        · rw [ite_eq_right hjt] at hj
          by_cases ho : W0.waiting.val[j]? = some true
          · exact le_of_lt (lt_of_le_of_lt hρπ (I.outerHigh j σ ho hσ))
          · obtain ⟨-, -, -, -, hti, -⟩ := ours_below I.ord ⟨hj, ho⟩ hjt
            exact lw_le hti hσ hρ
      have hMa : ({ W with waiting := W.waiting.set t true } : eval.query.world.World).canon.val[t.val]? =
          some none → ∃ H : List Key → Prop, CanonModel w wid H ρ ∧ H T ∧ ∀ T', H T' → G T' := by
        intro hcn
        obtain ⟨σ, hσ, -, hor⟩ := I.entries t (by simp)
        rw [hρ] at hσ
        cases hσ
        rcases hor with ha | ⟨-, -, -, c, hc, -⟩
        · exact hM T ρ I.good ha
        · change W.canon.val[t.val]? = _ at hcn
          rw [hc] at hcn
          cases hcn
      have hPa : ∀ T', T <+: T' → Done w T' ρ ρ → CompP w A Ask π T' ρ := by
        intro T' hT' hd'
        obtain ⟨σ, hσ, -, hor⟩ := I.entries t (by simp)
        rw [hρ] at hσ
        cases hσ
        rcases hor with ha | ⟨ρ', ha, hd, -⟩
        · exact ⟨hρπ, ρ, hAskP _ _ _ hT' ha, hd'⟩
        · exact ⟨hρπ, ρ', hAskP _ _ _ hT' ha, done_prefix hT' hd⟩
      have hC' : ComputeSpec nodes W.ctx w A wid gc G (CompP w A Ask π) := by
        rw [I.ctx]; exact hC
      have hwt1 : (W.waiting.set t true).val[t.val]? = some true := by
        rw [hv0v]; exact List.getElem?_set_self hwtl
      have hask : ∀ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[t.val]? = some v →
          AllFin nodes heap W ps v.val := by
        intro v hv
        obtain ⟨bb, hbb⟩ : ∃ b, W.waiting.val[t.val]? = some b :=
          ⟨_, List.getElem?_eq_getElem hwtl⟩
        cases bb
        · exact I.rep.askedFin t.val v hbb hfb hv
        · have hk : st0.length < (st0 ++ [t]).length := by simp
          have e : (st0 ++ [t])[st0.length] = t := by simp
          intro p hp
          obtain ⟨ρ', j, h1, h2, h3⟩ := I.askTop st0.length hk v (by rw [e]; exact hbb)
            (by rw [e]; exact hfb) (by rw [e]; exact hv) p hp
          refine ⟨ρ', j, h1, h2, ?_⟩
          rcases h3 with h3 | ⟨q, hq, hkq, -⟩
          · exact h3
          · simp at hq; omega
      step with advance_spec hn E grows_ensG hgc (kidsSpec_ensG nodes) h64 (ρ := ρ) hC'
        (W := { W with waiting := W.waiting.set t true }) (heap := heap) (ps := ps) (T := T) hPa
        (by show WalkSpec nodes W.ctx w wid ensG; rw [I.ctx]; exact hwalk)
        (by show RequestRep heap W.ctx.request w.ctx.req; rw [I.ctx]; exact I.req)
        (by show SiteSpec nodes W.ctx w; rw [I.ctx]; exact hsite)
        I.wf I.cs (worldRep_waiting I.rep (by rw [hv0v, List.length_set]; exact I.rep.waitingLen)
          (by rw [hv0v]; exact waitFlag_set hwtl (Or.inl rfl)))
        I.good hρ hMa hwait I.wanted hwt1 hask
        (by show advB ensG gc (load W heap ps) + 2 ≤ _; omega)
        (by show T.length + load W heap ps + 3 ≤ _; omega)
        (by show W.reached.entries.val.length + load W heap ps + 3 ≤ _; omega) as
        ⟨r, Wy, heapy, hpost⟩
      obtain ⟨hext, hwfy, hcsy, hctxy, hk, hrk, hak, psy, Ty, hpy, hTy, hGy, hrepy, hly, hTly, hres⟩ :=
        hpost
      have hly' : load Wy heapy psy ≤ advB ensG gc (load W heap ps) := hly
      have hTly' : Ty.length + Wy.reached.entries.val.length ≤
          T.length + W.reached.entries.val.length + advB ensG gc (load W heap ps) := hTly
      have hwy : ∃ k, Wy.waiting.val = (W.waiting.set t true).val ++ List.replicate k false :=
        hk.2.2.1
      cases r with
      | Ok u =>
        obtain ⟨hwant, hfy⟩ := hres
        dsimp only
        obtain ⟨kw, hkw⟩ := hwy
        have hwy1 : Wy.waiting.val[t.val]? = some true := by
          rw [hkw, List.getElem?_append_left (by rw [hv0v, List.length_set]; exact hwtl), hv0v]
          exact List.getElem?_set_self hwtl
        step with index_mut_usize_spec' hwy1 as ⟨q3, hq3⟩
        subst hq3
        refine spec_bind (hrsz stack rfl) fun s hs => ?_
        refine (spec_ok _).mpr ?_
        obtain ⟨J, hlex⟩ := turn_ok hAskP hD I hfb hv0v hext hwfy hcsy hctxy hk hpy hTy hGy hrepy
          hwant hfy hak hrk (v := Wy.waiting.set t false) (by simp)
          (turn_ok_load hgc I hly hTly _)
        exact ⟨_, ⟨st0, psy, Ty, aw, e + 1, hs, J, bot_pop hbot hfy, rfl⟩,
          by rw [List.concat_eq_append]; exact hlex⟩
      | Err q =>
        obtain ⟨σq, hσq, hunf, hfo, hcase⟩ := hres
        dsimp only
        obtain ⟨kw, hkw⟩ := hwy
        have hflags := flags_err hv0v hwtl hkw
        have hcanWy : ∀ (i : Nat) (j : Usize), W.canon.val[i]? = some (some j) →
            Wy.canon.val[i]? = some (some j) := hk.2.1
        obtain ⟨hpq, hBw, hpw⟩ := err_pushable hAskP hS I hρ hk hpy hTy hGy
          (B := advB ensG gc (load W heap ps)) hcase
        have hnw : ∀ σ, Pushable w A Ask Wy psy Ty t.val ρ σ →
            ∀ i : Nat, psy[i]? = some σ → Wy.waiting.val[i]? ≠ some true :=
          fun σ hσ => pushable_notWaiting I hρ (fun i hi h => ((hflags.1 i hi).mp h)) hcanWy hpy
            hrepy.table.2.1 hσ
        step with alloc.slice.Slice.to_vec_spec eval.outcome.Place.Insts.CoreCloneClone
          (alloc.vec.Vec.deref Wy.wanted) (fun x _ => rfl) as
          ⟨more, hmore⟩
        have hmv : more.val = Wy.wanted.val := by
          have := congrArg Slice.val hmore
          simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using this.symm
        have hlpsy : psy.length ≤ load Wy heapy psy := by unfold load; omega
        have hBw' : Wy.wanted.val.length ≤ advB ensG gc (load W heap ps) := hBw
        have hml : (alloc.vec.Vec.len more).val = Wy.wanted.val.length := by
          rw [← hmv]; simp
        step with push_loop_spec (W1 := { Wy with wanted := alloc.vec.Vec.new eval.outcome.Place })
          hn hwfy (worldRep_wanted hrepy _) more (fun σ => Pushable w A Ask Wy psy Ty t.val ρ σ)
          (by
            intro x hx
            rw [hmv] at hx
            obtain ⟨σ, hσ, hpσ⟩ := hpw x hx
            exact ⟨σ, hσ, hpσ, hnw σ hpσ⟩)
          stack (alloc.vec.Vec.len more) (by rw [hml, hmv])
          (by rw [hml]; clear hly hTly hBw hcase; omega)
          (by rw [hml, hlen]; clear hly hTly hBw hcase; omega) as ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12,
            x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, W', st', ps', Ls, hx, hg, hr, kk, hfk,
            h', hpp, hpl, hst', hLs, hLi, hLm⟩
        simp only [tup, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl⟩ := hx
        have hklen : (alloc.vec.Vec.len more).val = Wy.wanted.val.length := hml
        have hnwq : ∀ i : Nat, ps'[i]? = some σq → W'.waiting.val[i]? ≠ some true :=
          notWaiting_grown hg hrepy.waitingLen hpp (hnw σq hpq)
        step with push_need_spec (W := W') hn hwfy h' hσq hnwq (by rw [hklen] at hpl; omega)
          (by
            have := length_foldl_pushTop_le Ls stack.val
            rw [hst']
            rw [hLs, hklen, hlen] at this
            omega) as
          ⟨Wf, stack2, psf, iq, hpsf, hiq, hrepf, hpad, hpf, hstf⟩
        obtain ⟨pctx, pwant, preach, pren, pcan, ⟨kf, hkf⟩, ⟨kw2, hkw2⟩⟩ :=
          push_facts hg hr ⟨kk, hfk⟩ hpad
        have hfinWy : Wf.finished.val = Wy.finished.val ++ List.replicate kf false := hkf
        have hwaitWf : Wf.waiting.val = (W.waiting.set t true).val ++ List.replicate (kw + kw2) false := by
          rw [hkw2, show ({ Wy with wanted := alloc.vec.Vec.new eval.outcome.Place } :
            eval.query.world.World).waiting = Wy.waiting from rfl, hkw, List.append_assoc,
            List.replicate_add]
        have hpsfl : psf.length ≤ ps'.length + 1 := by
          rcases hpsf with e' | ⟨-, e'⟩ <;> subst e' <;> simp
        have hlf : load Wf heapy psf ≤ load Wy heapy psy + Ls.length + 1 := by
          unfold load
          rw [pren]
          show _ + _ + Wy.renamer.memo.entries.val.length + _ ≤ _
          rw [hklen] at hpl hLs
          omega
        have hN : ∀ u ∈ Ls ++ [iq], ∃ σ, psf[u.val]? = some σ ∧
            Pushable w A Ask Wy psy Ty t.val ρ σ := by
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · obtain ⟨σ, hσ, hσu⟩ := hLi u hu
            exact ⟨σ, getElem?_of_prefix hpf hσu, hσ⟩
          · rw [List.mem_singleton] at hu
            subst hu
            exact ⟨σq, hiq, hpq⟩
        have hkyf : ∀ S : Nat → Prop, AskedKeep Wy Wf S := fun S =>
          askedKeep_trans (W' := { Wy with wanted := alloc.vec.Vec.new eval.outcome.Place })
            (askedKeep_same rfl S) (askedKeep_trans (askedKeep_grown hg S) (askedKeep_padded hpad S))
        have htly : t.val < Wy.asked.val.length := by
          rw [hrepy.askedLen]; exact lt_of_lt_of_le htl hpy.length_le
        have haskt : ∀ v : alloc.vec.Vec eval.outcome.Place, Wf.asked.val[t.val]? = some v →
            ∀ p ∈ v.val, ∃ (ρ' : Place) (j : Nat), PlaceRep nodes heapy p ρ' ∧ psf[j]? = some ρ' ∧
              (Wf.finished.val[j]? = some true ∨ ∃ u ∈ Ls ++ [iq], u.val = j) := by
          intro v hv p hp
          have h0 : Wy.asked.val[t.val]? = some Wy.asked.val[t.val] := List.getElem?_eq_getElem htly
          have e := (hkyf (fun _ => True) _ _ trivial h0).symm.trans hv
          cases e
          rcases hfo _ h0 p hp with hpq | ⟨ρ', j, h1, h2, h3⟩
          · rcases List.mem_cons.mp hpq with rfl | hpw
            · exact ⟨σq, iq.val, hσq, hiq, Or.inr ⟨iq, by simp, rfl⟩⟩
            · rw [← hmv] at hpw
              obtain ⟨m, hm, hmp⟩ := List.getElem_of_mem hpw
              obtain ⟨u, hu, σ, hσ, hσu⟩ := hLm m p (by rw [hml, ← hmv]; exact hm)
                (by rw [← hmp]; exact List.getElem?_eq_getElem hm)
              exact ⟨σ, u.val, hσ, getElem?_of_prefix hpf hσu,
                Or.inr ⟨u, List.mem_append_left _ hu, rfl⟩⟩
          · exact ⟨ρ', j, h1, getElem?_of_prefix (hpp.trans hpf) h2, Or.inl (fin_of_pad hfinWy j h3)⟩
        have hrkyf : RecKeep Wy Wf := fun i r hi hr =>
          (keepsR_padded hpad).2.1 i r ((keeps_grown hg).1 i hi) ((keepsR_grown hg).2.1 i r hi hr)
        obtain ⟨J, hlex, hhead⟩ := turn_err hAskP hD I hρ (Wy := Wy) (Wf := Wf) hext hwfy hcsy
          (pctx.trans hctxy)
          (fun i h => fin_of_pad hfinWy i (hk.1 i h)) hcanWy
          (fun i j h => canon_of_prefix pcan i j h)
          (flags_pad hwtl (by rw [hwaitWf, hv0v])) (by rw [pwant]; rfl) hpy (hpp.trans hpf) hTy hGy
          hrepf (S' := (Ls ++ [iq]).foldl pushTop (st0 ++ [t]))
          (foldl_pushTop (st0 ++ [t]) I.nodup (Ls ++ [iq])) hN hiq
          (notFin_pad hunf hrepy.finishedLen (hpp.trans hpf) hfinWy)
          (turn_err_load hgc I (foldl_pushTop (st0 ++ [t]) I.nodup (Ls ++ [iq])) hly' hTly'
            (by rw [hLs, hklen]; exact hBw') hlf preach)
          (askedKeep_trans (askedKeep_sub hak fun _ h => h) (hkyf _))
          (recKeep_trans hrk hk.1 hrkyf)
          haskt
        have hst2 : stack2.val = (Ls ++ [iq]).foldl pushTop (st0 ++ [t]) := by
          rw [hstf, hst', hst, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hbot2 : ((Ls ++ [iq]).foldl pushTop (st0 ++ [t])).head? = some id0 := by
          rw [hhead]
          rcases hbot with h | ⟨h, -⟩
          · exact h
          · simp at h
        exact ⟨_, ⟨(Ls ++ [iq]).foldl pushTop (st0 ++ [t]), psf, Ty, _, e + 1, hst2, J,
          Or.inl hbot2, rfl⟩,
          by rw [List.concat_eq_append]; exact hlex⟩
    · rw [advance_finished (W := { W with waiting := W.waiting.set t true }) hfb, bind_ok]
      have hw1 : (W.waiting.set t true).val[t.val]? = some true := by
        rw [hv0v]; exact List.getElem?_set_self hwtl
      step with index_mut_usize_spec' hw1 as ⟨q1, hq1⟩
      subst hq1
      refine spec_bind (hrsz stack rfl) fun s hs => ?_
      refine (spec_ok _).mpr ?_
      have hv1 : ((W.waiting.set t true).set t false).val = W.waiting.val.set t.val false := by simp
      obtain ⟨J, hlex⟩ := turn_fin I hfb hv1 (turn_fin_load I _)
      exact ⟨_, ⟨st0, ps, T, aw, e, hs, J, bot_pop hbot hfb, rfl⟩,
        by rw [List.concat_eq_append]; exact hlex⟩

end Turn

end Lemma.Link.QueryWorld
