module
public import Proofs.Query.RoomLedgerPush
public import Proofs.Query.RustWorldEnsure7

/-! The room of `World::ensure`, route B, layer 3 (rd-run-8): the loop of `ensure` in the ledger form.
The room of the invariant `EInv` is the ledger of the world (`ledgerRm`: `LedgerInv`, `DecCover` and `FamInv`;
with `EInv.rep` it is `WorldLedger`). A turn takes the static count of the universes (`UnivFits`) and
`4 * S + 2 ≤ Usize.max`, and gives the ledger back: `advance_ledger_spec` for the step, then
`push_loop_ledger_spec` and `push_need_indexed` for the retries at existing table slots (the stack holds each id once,
`EInv.nodup`, so it is at most as long as the table). No bound is iterated: the room is the same at
every turn, whatever the number of turns. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room

/-- `j` is above `a` on the stack `st`. -/
def Above (st : List Usize) (a j : Nat) : Prop :=
  ∃ u v : Usize, u.val = a ∧ v.val = j ∧ List.Sublist [u, v] st

/-- **The order of `ensure` for the ghost** (rd-run-16, fact 2 of rd-run-15): every ghost place of a
waiting entry of the stack that is not finished is finished or above it on the stack (the place a
rule error of the entry stopped at was pushed above it, and stays above it until `advance`
finishes it; `EInv.askTop` for the places asked). -/
def Fact2 (W : eval.query.world.World) (ps : List Place) (st : List Usize)
    (eg : Place → List Place) : Prop :=
  ∀ a ∈ st, ∀ ρ, ps[a.val]? = some ρ → W.waiting.val[a.val]? = some true →
    W.finished.val[a.val]? = some false → ∀ x ∈ eg ρ, ∃ j : Nat, ps[j]? = some x ∧
      (W.finished.val[j]? = some true ∨ Above st a.val j)

/-- **The room of the loop of `ensure` in the ledger**: the world has a ledger at the places and the
roots met of the state (`LedgerInv`, `DecCover`), the ghost of the runs (`GhostInv`) and the order
of the stack for the ghost (`Fact2`); the turns do not enter. -/
def ledgerRm (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (SD : Place → List Place → Prop) : ERoom :=
  fun W heap st ps T _ =>
  ∃ (rs : Runs) (ob : List SObj) (eg : Place → List Place),
    LedgerInv nodes P A N (U.current T) heapB W heap ps T rs ob ∧ DecCover nodes ((U.current T).atMemo T) (Kq P A N) w heap W ps ∧
    FamInv nodes w W heap ps ∧ GhostInv nodes SD w heap W ps rs eg (fun _ => False) ∧ Fact2 W ps st eg

section Room

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {SD : Place → List Place → Prop}

/-- The room of a world with a ledger, a ghost and the order of its stack. -/
theorem ledgerRm_of {heap : eval.heap.Heap} {W : eval.query.world.World} {wid : Bool}
    {ps : List Place} {T : List Key} {rs : Runs} {ob : List SObj} {eg : Place → List Place}
    (h : WorldLedger nodes P A N (U.current T) heapB heap W w wid ps T rs ob)
    (hg : GhostInv nodes SD w heap W ps rs eg (fun _ => False)) {st : List Usize}
    (h2 : Fact2 W ps st eg) (e : Nat) :
    ledgerRm nodes P A N U heapB w SD W heap st ps T e :=
  ⟨rs, ob, eg, h.ledger, h.mat, h.fams, hg, h2⟩

/-- The ledger of a world of the model with its room. -/
theorem worldLedger_of_rm {heap : eval.heap.Heap} {W : eval.query.world.World} {wid : Bool}
    {ps : List Place} {T : List Key} {st : List Usize} {e : Nat}
    (hr : WorldRep nodes heap W w wid ps T) (h : ledgerRm nodes P A N U heapB w SD W heap st ps T e) :
    ∃ rs ob eg, WorldLedger nodes P A N (U.current T) heapB heap W w wid ps T rs ob ∧
      GhostInv nodes SD w heap W ps rs eg (fun _ => False) ∧ Fact2 W ps st eg := by
  obtain ⟨rs, ob, eg, hl, hd, hF, hg, h2⟩ := h
  exact ⟨rs, ob, eg, ⟨hr, hl, hd, hF⟩, hg, h2⟩

/-- The ledger of a world whose places wanted are replaced. -/
theorem worldLedger_wanted {heap : eval.heap.Heap} {W : eval.query.world.World} {wid : Bool}
    {ps : List Place} {T : List Key} {rs : Runs} {ob : List SObj}
    (h : WorldLedger nodes P A N U heapB heap W w wid ps T rs ob)
    (v : alloc.vec.Vec eval.outcome.Place) :
    WorldLedger nodes P A N U heapB heap { W with wanted := v } w wid ps T rs ob :=
  ⟨worldRep_wanted h.rep v, ledger_world h.ledger rfl rfl h.ledger.places h.ledger.psNodup, h.mat, h.fams⟩

/-- The ghost of a world whose flags of the places waiting change only at places that are
finished or have no ghost, or become waiting. -/
theorem ghost_waiting {heap : eval.heap.Heap} {W : eval.query.world.World} {ps : List Place}
    {rs : Runs} {eg : Place → List Place} {ex : Place → Prop}
    (h : GhostInv nodes SD w heap W ps rs eg ex) (v : alloc.vec.Vec Bool)
    (hv : ∀ (i : Nat) (π : Place), ps[i]? = some π → W.finished.val[i]? = some false →
      eg π ≠ [] → W.waiting.val[i]? = some true → v.val[i]? = some true) :
    GhostInv nodes SD w heap { W with waiting := v } ps rs eg ex :=
  ⟨h.run, h.nodup, h.dem, h.out, fun i π hi hf hn => hv i π hi hf hn (h.wait i π hi hf hn)⟩

end Room

/-! ## The order of the stack for the ghost -/

theorem not_above_last {st : List Usize} {t : Usize} (ht : t ∉ st) (j : Nat) :
    ¬ Above (st ++ [t]) t.val j := by
  rintro ⟨u, v, hu, -, hs⟩
  have e : u = t := usize_ext hu
  subst e
  obtain ⟨r1, r2, he, h1, h2⟩ := List.sublist_append_iff.mp hs
  rcases r1 with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
  · simp at he; subst he; have := h2.length_le; simp at this
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact ht (h1.subset List.mem_cons_self)
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact ht (h1.subset List.mem_cons_self)
  · simp at he

/-- Above `a` on `st ++ [t]` is above it on `st`, or it is `t`. -/
theorem stk_above_pop {st : List Usize} {t : Usize} {a j : Nat} (h : Above (st ++ [t]) a j) :
    j = t.val ∨ Above st a j := by
  obtain ⟨u, v, hu, hv, hs⟩ := h
  obtain ⟨r1, r2, he, h1, h2⟩ := List.sublist_append_iff.mp hs
  rcases r2 with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp only [List.append_nil] at he; subst he; exact Or.inr ⟨u, v, hu, hv, h1⟩
  · have hx : x = t := List.mem_singleton.mp (h2.subset List.mem_cons_self)
    rcases r1 with _ | ⟨z, _ | ⟨z', r'⟩⟩
    · simp at he
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨-, rfl, -⟩ := he
      left; rw [← hv, hx]
    · simp at he
  · have := h2.length_le; simp at this

/-- `pushTop` keeps the entries not pushed in their order. -/
theorem above_pushTop {st : List Usize} {u : Usize} {a j : Nat} (h : Above st a j) (ha : a ≠ u.val) :
    Above (pushTop st u) a j := by
  obtain ⟨x, y, hx, hy, hs⟩ := h
  unfold pushTop
  by_cases hyu : y = u
  · subst hyu
    have hxm : x ∈ st.erase y := by
      rw [List.mem_erase_of_ne (fun e => ha (by rw [← hx, e]))]
      exact hs.subset List.mem_cons_self
    exact ⟨x, y, hx, hy, (List.singleton_sublist.mpr hxm).append (List.Sublist.refl [y])⟩
  · have hxu : x ≠ u := fun e => ha (by rw [← hx, e])
    have h1 : ([x, y] : List Usize).erase u = [x, y] := by
      rw [List.erase_of_not_mem]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hxu, Ne.symm hyu⟩
    have h2 := hs.erase u
    rw [h1] at h2
    exact ⟨x, y, hx, hy, h2.trans (List.sublist_append_left _ _)⟩

/-- `pushTop` puts the place on top, above every other entry. -/
theorem above_pushTop_top {st : List Usize} {u : Usize} {a : Nat} (hm : ∃ x ∈ st, x.val = a)
    (ha : a ≠ u.val) : Above (pushTop st u) a u.val := by
  obtain ⟨x, hx, rfl⟩ := hm
  have hxm : x ∈ st.erase u := by
    rw [List.mem_erase_of_ne (fun e => ha (by rw [e]))]
    exact hx
  exact ⟨x, u, rfl, rfl, (List.singleton_sublist.mpr hxm).append (List.Sublist.refl [u])⟩

theorem stk_mem_pushTop {st : List Usize} {u x : Usize} : x ∈ pushTop st u ↔ x = u ∨ (x ∈ st ∧ x ≠ u) := by
  unfold pushTop
  rw [List.mem_append, List.mem_singleton]
  by_cases h : x = u
  · simp [h]
  · rw [List.mem_erase_of_ne h]; simp [h]

theorem mem_foldl_pushTop : ∀ (L st : List Usize) (x : Usize),
    x ∈ L.foldl pushTop st → x ∈ L ∨ x ∈ st
  | [], st, x, h => Or.inr h
  | u :: L, st, x, h => by
    rcases mem_foldl_pushTop L (pushTop st u) x h with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases stk_mem_pushTop.mp h with rfl | ⟨h, -⟩
      · exact Or.inl List.mem_cons_self
      · exact Or.inr h

theorem mem_foldl_pushTop_of : ∀ (L st : List Usize) (x : Usize), x ∈ st →
    x ∈ L.foldl pushTop st
  | [], st, x, h => h
  | u :: L, st, x, h => by
    refine mem_foldl_pushTop_of L (pushTop st u) x ?_
    by_cases e : x = u
    · exact stk_mem_pushTop.mpr (Or.inl e)
    · exact stk_mem_pushTop.mpr (Or.inr ⟨h, e⟩)

/-- The pushes keep the order of the entries not pushed. -/
theorem above_foldl_pushTop : ∀ (L st : List Usize) {a j : Nat}, Above st a j →
    (∀ u ∈ L, a ≠ u.val) → Above (L.foldl pushTop st) a j
  | [], _, _, _, h, _ => h
  | u :: L, st, _, _, h, hL =>
    above_foldl_pushTop L (pushTop st u) (above_pushTop h (hL u List.mem_cons_self))
      fun v hv => hL v (List.mem_cons_of_mem _ hv)

/-- The last place pushed is above every entry not pushed. -/
theorem above_foldl_last (L st : List Usize) (iq : Usize) {a : Usize} (ha : a ∈ st)
    (hL : ∀ u ∈ L ++ [iq], a.val ≠ u.val) : Above ((L ++ [iq]).foldl pushTop st) a.val iq.val := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine above_pushTop_top ⟨a, ?_, rfl⟩ (hL iq (by simp))
  exact mem_foldl_pushTop_of L st a ha

/-- **`Fact2` after the top is popped** (finished). -/
theorem fact2_pop {W W' : eval.query.world.World} {ps ps' : List Place} {st0 : List Usize}
    {t : Usize} {eg eg' : Place → List Place} {ρ : Place} (h2 : Fact2 W ps (st0 ++ [t]) eg)
    (hnd : (st0 ++ [t]).Nodup) (hnp : ps.Nodup) (hps : ps <+: ps')
    (hent : ∀ a ∈ st0 ++ [t], a.val < ps.length)
    (hfk : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    (hwt : ∀ a ∈ st0, W'.waiting.val[a.val]? = some true → W.waiting.val[a.val]? = some true)
    (hfa : ∀ a ∈ st0, W'.finished.val[a.val]? = some false → W.finished.val[a.val]? = some false)
    (hft : W'.finished.val[t.val]? = some true) (hρt : ps[t.val]? = some ρ)
    (heq : ∀ ρ', ρ' ≠ ρ → eg' ρ' = eg ρ') : Fact2 W' ps' st0 eg' := by
  intro a ha σ hσ hwa hfa' x hx
  have hat : a ≠ t := fun e => by
    subst e
    exact (List.nodup_append.mp hnd).2.2 a ha a List.mem_cons_self rfl
  have hal := hent a (List.mem_append_left _ ha)
  obtain ⟨σ0, hσ0⟩ : ∃ σ0, ps[a.val]? = some σ0 := ⟨_, List.getElem?_eq_getElem hal⟩
  have e : σ0 = σ := Option.some.inj ((getElem?_of_prefix hps hσ0).symm.trans hσ)
  subst e
  have hne : σ0 ≠ ρ := fun e => hat (usize_ext (idx_eq hnp hσ0 (e ▸ hρt)))
  rw [heq σ0 hne] at hx
  obtain ⟨j, hj, hor⟩ := h2 a (List.mem_append_left _ ha) σ0 hσ0 (hwt a ha hwa) (hfa a ha hfa') x hx
  refine ⟨j, getElem?_of_prefix hps hj, ?_⟩
  rcases hor with hf | hab
  · exact Or.inl (hfk j hf)
  · rcases stk_above_pop hab with rfl | hab
    · exact Or.inl hft
    · exact Or.inr hab

/-- **`Fact2` after the pushes of a step that stopped at `σ`** (`iq`, pushed last): the entry `t`
gains `σ`, above it; the pushes keep the order of the entries not pushed, and an entry pushed does
not wait. -/
theorem fact2_push {W W' : eval.query.world.World} {ps ps' : List Place} {st0 : List Usize}
    {t : Usize} {eg eg' : Place → List Place} {ρ σ : Place} (h2 : Fact2 W ps (st0 ++ [t]) eg)
    (hnd : (st0 ++ [t]).Nodup) (hnp : ps.Nodup) (hps : ps <+: ps')
    (hent : ∀ a ∈ st0 ++ [t], a.val < ps.length)
    (hfk : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    (hwt : ∀ a ∈ st0, W'.waiting.val[a.val]? = some true → W.waiting.val[a.val]? = some true)
    (hfa : ∀ a ∈ st0, W'.finished.val[a.val]? = some false → W.finished.val[a.val]? = some false)
    (hρt : ps[t.val]? = some ρ) (heg : EgFin W ps eg ρ)
    (heq : ∀ ρ', ρ' ≠ ρ → eg' ρ' = eg ρ') (hsub : ∀ x ∈ eg' ρ, x ∈ eg ρ ∨ x = σ)
    (L : List Usize) (iq : Usize) (hσ : ps'[iq.val]? = some σ)
    (hnw : ∀ u ∈ L ++ [iq], W'.waiting.val[u.val]? ≠ some true) :
    Fact2 W' ps' ((L ++ [iq]).foldl pushTop (st0 ++ [t])) eg' := by
  intro a ha τ hτ hwa hfa' x hx
  have hnL : ∀ u ∈ L ++ [iq], a.val ≠ u.val := fun u hu e => hnw u hu (by rw [← e]; exact hwa)
  have ha' : a ∈ st0 ++ [t] := by
    rcases mem_foldl_pushTop (L ++ [iq]) (st0 ++ [t]) a ha with h | h
    · exact absurd rfl (hnL a h)
    · exact h
  have hal := hent a ha'
  obtain ⟨τ0, hτ0⟩ : ∃ τ0, ps[a.val]? = some τ0 := ⟨_, List.getElem?_eq_getElem hal⟩
  have e : τ0 = τ := Option.some.inj ((getElem?_of_prefix hps hτ0).symm.trans hτ)
  subst e
  by_cases hat : a = t
  · subst hat
    have e : τ0 = ρ := Option.some.inj (hτ0.symm.trans hρt)
    subst e
    rcases hsub x hx with hx | rfl
    · obtain ⟨j, hj, hf⟩ := heg x hx
      exact ⟨j, getElem?_of_prefix hps hj, Or.inl (hfk j hf)⟩
    · exact ⟨iq.val, hσ, Or.inr (above_foldl_last L (st0 ++ [a]) iq ha' hnL)⟩
  · have ha0 : a ∈ st0 := by
      rcases List.mem_append.mp ha' with h | h
      · exact h
      · exact absurd (List.mem_singleton.mp h) hat
    have hne : τ0 ≠ ρ := fun e => hat (usize_ext (idx_eq hnp hτ0 (e ▸ hρt)))
    rw [heq τ0 hne] at hx
    obtain ⟨j, hj, hor⟩ := h2 a ha' τ0 hτ0 (hwt a ha0 hwa) (hfa a ha0 hfa') x hx
    refine ⟨j, getElem?_of_prefix hps hj, ?_⟩
    rcases hor with hf | hab
    · exact Or.inl (hfk j hf)
    · exact Or.inr (above_foldl_pushTop (L ++ [iq]) (st0 ++ [t]) hab hnL)

/-- The ghost places of the top of the stack are finished. -/
theorem egFin_top {nodes : List ir.program.Node} {SD : Place → List Place → Prop} {w : World}
    {heap : eval.heap.Heap} {W : eval.query.world.World} {ps : List Place} {rs : Runs}
    {eg : Place → List Place} {st0 : List Usize} {t : Usize} {ρ : Place}
    (hg : GhostInv nodes SD w heap W ps rs eg (fun _ => False)) (h2 : Fact2 W ps (st0 ++ [t]) eg)
    (hnd : (st0 ++ [t]).Nodup) (hρ : ps[t.val]? = some ρ)
    (hf : W.finished.val[t.val]? = some false) : EgFin W ps eg ρ := by
  intro x hx
  have hn : eg ρ ≠ [] := List.ne_nil_of_mem hx
  have hw := hg.wait t.val ρ hρ hf hn
  obtain ⟨j, hj, hor⟩ := h2 t (by simp) ρ hρ hw hf x hx
  rcases hor with h | h
  · exact ⟨j, hj, h⟩
  · have ht : t ∉ st0 := fun hm => (List.nodup_append.mp hnd).2.2 t hm t List.mem_cons_self rfl
    exact absurd h (not_above_last ht j)

/-- Every intervening top is above the suspended parent until that parent
itself advances. Moving an already queued ID to the top keeps the parent. -/
theorem class_before_retry {w : World} {parent : Usize} {a b : ClassStack}
    (present : parent ∈ a.stack)
    (turns : Relation.ReflTransGen (fun x y => ∃ i event, i ≠ parent ∧ ClassTurn w i x y event) a b) :
    parent ∈ b.stack ∧ ClassInterval w (some parent) a b := by
  induction turns with
  | refl => exact ⟨present,.refl⟩
  | tail prev step ih =>
    obtain ⟨i,event,other,turn⟩ := step
    obtain ⟨present,interval⟩ := ih
    have evidence {x y : ClassStack} (move : ClassTurn w i x y event) (there : parent ∈ x.stack) :
        parent ∈ y.stack ∧ [parent,i].Sublist x.stack := by
      cases move with
      | pop distinct slot grown stable growth =>
        have mem := (List.mem_append.mp there).resolve_right (fun h => other (List.mem_singleton.mp h).symm)
        exact ⟨mem,(List.singleton_sublist.mpr mem).append (.refl [i])⟩
      | walk trace grown first wait slot guard =>
        have mem := (List.mem_append.mp there).resolve_right (fun h => other (List.mem_singleton.mp h).symm)
        refine ⟨?_,(List.singleton_sublist.mpr mem).append (.refl [i])⟩
        apply stk_mem_pushTop.mpr
        exact or_iff_not_imp_left.mpr (fun different => ⟨there,different⟩)
      | needs more slot grown sources otherNeed =>
        have mem := (List.mem_append.mp there).resolve_right (fun h => other (List.mem_singleton.mp h).symm)
        exact ⟨mem_foldl_pushTop_of _ _ _ there,(List.singleton_sublist.mpr mem).append (.refl [i])⟩
    obtain ⟨still,above⟩ := evidence turn present
    exact ⟨still,interval.tail ⟨i,event,above,turn⟩⟩

/-- A flag not finished after a step that keeps the finished flags was not finished before. -/
theorem fin_false_back {f f' : List Bool} (hk : ∀ i : Nat, f[i]? = some true → f'[i]? = some true)
    {a : Nat} (hl : a < f.length) (h : f'[a]? = some false) : f[a]? = some false := by
  obtain ⟨b, hb⟩ : ∃ b, f[a]? = some b := ⟨_, List.getElem?_eq_getElem hl⟩
  cases b
  · exact hb
  · rw [hk a hb] at h; cases h

/-- A flag set in a padded list was set before the padding. -/
theorem true_of_pad {f f' : List Bool} {k : Nat} (h : f' = f ++ List.replicate k false) {i : Nat}
    (hi : f'[i]? = some true) : f[i]? = some true := by
  rw [h] at hi
  by_cases hil : i < f.length
  · rwa [List.getElem?_append_left hil] at hi
  · rw [List.getElem?_append_right (by omega)] at hi
    simp [List.getElem?_replicate] at hi

/-- The state and class that were saved when a parent suspended. -/
structure WaitingClass where
  parent : Usize
  root : Key
  saved : ClassStack

/-- Only the resumed parent releases its frame. Siblings already queued on
the stack can move without releasing any suspended parent's allowance. -/
def nextClasses (frames : List WaitingClass) (i : Usize) (next : ClassStack) (event : Option Key) :
    List WaitingClass :=
  let older := frames.filter (fun f => f.parent != i)
  match event with
  | none => older
  | some root => ⟨i,root,next⟩ :: older

/-- The event carried by each turn determines the outstanding frames.
Class waits are recorded even when the class was already in the table. -/
inductive ClassHistory (w : World) (start : ClassStack) : ClassStack → List WaitingClass → Prop where
  | start : ClassHistory w start start []
  | next {a b frames i event} (past : ClassHistory w start a frames)
      (active : i ∈ a.stack) (turn : ClassTurn w i a b event) :
      ClassHistory w start b (nextClasses frames i b event)

theorem ClassHistory.interval {w start now frames} (history : ClassHistory w start now frames) :
    ClassInterval w none start now := by
  induction history with
  | start => exact .refl
  | next past active turn ih => exact ih.tail ⟨_,_,active,turn⟩

theorem ClassHistory.pending {w start now frames} (history : ClassHistory w start now frames)
    {frame : WaitingClass} (inside : frame ∈ frames) :
    frame.parent ∈ now.stack ∧
    frame.saved.guarded w (some frame.parent) (some frame.root) ∧
    ClassInterval w (some frame.parent) frame.saved now := by
  induction history with
  | start => cases inside
  | @next a b frames i event past active turn ih =>
    have keep (old : frame ∈ frames.filter (fun f => f.parent != i)) := by
      obtain ⟨mem,diff⟩ := List.mem_filter.mp old
      obtain ⟨parent,guard,steps⟩ := ih mem
      have ⟨still,more⟩ := class_before_retry parent
        (Relation.ReflTransGen.single ⟨i,event,Ne.symm (bne_iff_ne.mp diff),turn⟩)
      exact And.intro still (And.intro guard (steps.trans more))
    cases event with
    | none => exact keep inside
    | some R =>
      rcases List.mem_cons.mp inside with eq | old
      · subst frame
        cases turn with
        | walk trace grown first wait slot guard =>
          refine ⟨?_,guard,.refl⟩
          apply stk_mem_pushTop.mpr
          exact or_iff_not_imp_left.mpr (fun different => ⟨active,different⟩)
      · exact keep old

/-- The actual lookup, its cursor and its suspended operand for each live
frame. The origin remains available after arbitrarily many nested pushes. -/
theorem ClassHistory.origin {w start now frames} (history : ClassHistory w start now frames)
    {frame : WaitingClass} (inside : frame ∈ frames) :
    ∃ initial input raw cur s n before nodes wid W heap q need,
      CanonPrefix w initial input frame.parent raw frame.saved.table before s cur ∧
      before <+: frame.saved.places ∧ FirstRoot (Place.path cur) s n ∧
      frame.root = (Place.path cur).take n ∧
      ClassWait nodes w wid frame.saved.table frame.root before frame.saved.places W heap q need := by
  induction history with
  | start => cases inside
  | @next a b frames i event past active turn ih =>
    cases event with
    | none => exact ih (List.mem_filter.mp inside).1
    | some R =>
      rcases List.mem_cons.mp inside with eq | old
      · subst frame
        cases turn with
        | walk trace grown first wait slot guard =>
          exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,trace,grown,first,rfl,wait⟩
      · exact ih (List.mem_filter.mp old).1

/-- Every saved class has its original representative budget at every turn
through retry, and the original physical indices still name their places. -/
theorem ClassHistory.reserved {w start now frames A L} (E : Env w A L)
    (history : ClassHistory w start now frames) {frame : WaitingClass} (inside : frame ∈ frames)
    {G ids}
    (old : PrefixSlots G ids (ins w frame.saved.table frame.root) frame.saved.places) :
    now.table = frame.saved.table ∧
    PrefixSlots G ids (ins w now.table frame.root) frame.saved.places ∧
    ∀ (i : Nat) p, frame.saved.places[i]? = some p → now.places[i]? = some p := by
  obtain ⟨_,guard,steps⟩ := history.pending inside
  exact ⟨(steps.stable E guard).1,steps.reservation E guard old⟩

/-- The retry of any outstanding frame, including a suspension after an earlier
rename. At a partial retry either the reservation has been released into the
table, or the retry table is still the saved one. At completion it is released. -/
theorem ClassHistory.retry {w start now frames A L} (E : Env w A L)
    (history : ClassHistory w start now frames) {frame : WaitingClass} (inside : frame ∈ frames)
    {G ids} (old : PrefixSlots G ids (ins w frame.saved.table frame.root) frame.saved.places)
    {raw Tf out s cur} (retry : CanonPrefix w now.table now.places frame.parent raw Tf out s cur) :
    (PrefixSlots G ids Tf frame.saved.places ∨
      (Tf = frame.saved.table ∧ PrefixSlots G ids (ins w Tf frame.root) frame.saved.places)) ∧
    ((∀ j, RootAt (Place.path cur) j → j ≤ s) → PrefixSlots G ids Tf frame.saved.places) := by
  obtain ⟨_,guard,steps⟩ := history.pending inside
  obtain ⟨_,_,p,_,_,_,_,_,_,_,_,_,_,prior,pre,first,root,wait⟩ := history.origin inside
  rw [root] at old ⊢
  have slot := getElem?_of_prefix (steps.stable E guard).2.2 (getElem?_of_prefix pre prior.slots.2)
  have both := Option.some.inj ((getElem?_of_prefix retry.slots.1 slot).symm.trans retry.slots.2)
  cases both
  obtain ⟨during,done⟩ := retry_saved_cursor E guard steps prior.loop first old retry
  exact ⟨during.imp_right (fun ⟨same,paid,_⟩ => ⟨same,paid⟩),done⟩

/-- The ordered allocating turns of one ensure, including the turns of nested
operands. Retry pushes and pops of finished slots preserve the physical table. -/
inductive EnsureAllocations (nodes : List ir.program.Node) (ctx : eval.context.Ctx)
    (w : World) (wid : Bool) (G : List Key → Prop) (root : Place) (initial : List Key) (start : List Place) :
    List Key → List Place → Prop where
  | startAt : EnsureAllocations nodes ctx w wid G root initial start initial start
  | advance {before after T Tf W heap W' heap' i raw result}
      (previous : EnsureAllocations nodes ctx w wid G root initial start T before)
      (slot : before[i.val]? = some raw) (context : W.ctx = ctx)
      (input : WorldRep nodes heap W w wid before T)
      (executed : W.advance heap i = ok (result,W',heap'))
      (output : WorldRep nodes heap' W' w wid after Tf)
      (extendsPlaces : before <+: after) (extendsTable : T <+: Tf) (admissible : G Tf)
      (frame : OperandFrame w root Tf raw (W.canon.val[i.val]? = some (some i)))
      (produced : AdvanceAllocation nodes w wid i raw W heap before T after Tf) :
      EnsureAllocations nodes ctx w wid G root initial start Tf after

theorem EnsureAllocations.restrict {nodes ctx w wid G root initial start T out base}
    (h : EnsureAllocations nodes ctx w wid G root initial start T out) (pre : base <+: initial) :
    base <+: T ∧ EnsureAllocations nodes ctx w wid (fun t => G t ∧ base <+: t) root initial start T out := by
  induction h with
  | startAt => exact ⟨pre,.startAt⟩
  | advance previous slot context input exec output kept ext run frame produced ih =>
    have next := ih.1.trans ext
    exact ⟨next,.advance ih.2 slot context input exec output kept ext ⟨run,next⟩ frame produced⟩

theorem EnsureAllocations.tablePrefix {nodes ctx w wid G root initial start T out}
    (h : EnsureAllocations nodes ctx w wid G root initial start T out) : initial <+: T := by
  induction h with
  | startAt => exact List.prefix_refl _
  | advance _ _ _ _ _ _ _ ext _ _ _ ih => exact ih.trans ext

/-- Locate a fresh physical slot at the turn that first appended it. The
prefixes preserve its index into the returned slots and its allocating choice
into the final representative table. -/
theorem EnsureAllocations.firstTurn {nodes ctx w wid G root initial start T out p}
    (h : EnsureAllocations nodes ctx w wid G root initial start T out)
    (fresh : p ∉ start) (inside : p ∈ out) :
    ∃ before after t tf, ∃ (W : eval.query.world.World), ∃ heap W' heap', ∃ (i : Usize), ∃ raw result, ∃ (j : Nat),
      EnsureAllocations nodes ctx w wid G root initial start t before ∧
      before[i.val]? = some raw ∧ W.ctx = ctx ∧ WorldRep nodes heap W w wid before t ∧
      W.advance heap i = ok (result,W',heap') ∧ WorldRep nodes heap' W' w wid after tf ∧
      G tf ∧ t <+: tf ∧ OperandFrame w root tf raw (W.canon.val[i.val]? = some (some i)) ∧ AdvanceAllocation nodes w wid i raw W heap before t after tf ∧
      p ∉ before ∧ before.length ≤ j ∧ after[j]? = some p ∧ after <+: out ∧ tf <+: T := by
  induction h with
  | startAt => exact (fresh inside).elim
  | @advance before after t tf W heap W' heap' i raw result previous slot context input exec output kept ext run frame produced ih =>
    by_cases old : p ∈ before
    · obtain ⟨a,b,t0,t1,v,h0,v1,h1,id,q,r,j,hist,atId,ctx0,w0,call,w1,adm,next,origin,prod,miss,lower,atJ,pre,grow⟩ := ih old
      exact ⟨a,b,t0,t1,v,h0,v1,h1,id,q,r,j,hist,atId,ctx0,w0,call,w1,adm,next,origin,prod,miss,lower,atJ,
        pre.trans kept,grow.trans ext⟩
    · obtain ⟨j,lower,atJ⟩ := fresh_slot_index kept old inside
      exact ⟨before,after,t,tf,W,heap,W',heap',i,raw,result,j,previous,slot,context,input,exec,
        output,run,ext,frame,produced,old,lower,atJ,List.prefix_refl _,List.prefix_refl _⟩

/-- The initial lookup and the subsequent allocating turns share the table at
the entry to the loop. -/
def EnsureProduction (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (G : List Key → Prop) (old out : List Place) (T Tf : List Key)
    (i : Usize) (raw : Place) : Prop :=
  ∃ start, (start = old ∨ (raw ∉ old ∧ start = old ++ [raw])) ∧ start[i.val]? = some raw ∧
    (raw ∉ old → InternAt nodes ctx w wid T raw) ∧ EnsureAllocations nodes ctx w wid G raw T start Tf out

/-- The first allocating turn of an ordinary ensure, including nested
advances. The input and output slots are those of this turn of the run. -/
def OrdinaryEnsureSlot (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (G : List Key → Prop) (T : List Key) (start out : List Place) (final : List Key)
    (root p : Place) : Prop :=
  ∃ before after t tf, ∃ (W : eval.query.world.World), ∃ heap W' heap', ∃ (i : Usize), ∃ raw result, ∃ (j : Nat),
    EnsureAllocations nodes ctx w wid G root T start t before ∧ before[i.val]? = some raw ∧
    W.ctx = ctx ∧ WorldRep nodes heap W w wid before t ∧ W.advance heap i = ok (result,W',heap') ∧
    WorldRep nodes heap' W' w wid after tf ∧ G tf ∧ tf <+: final ∧ p ∉ before ∧
    before.length ≤ j ∧ after[j]? = some p ∧ out[j]? = some p ∧
    T <+: tf ∧ OperandFrame w root tf raw (W.canon.val[i.val]? = some (some i)) ∧
    ((W.canon.val[i.val]? ≠ some (some i) ∧ ReadDestination nodes ctx w wid tf raw p) ∨
      (∃ τ, Done w tf raw raw ∧ MayReadOwn w raw τ ∧ ReadDestination nodes ctx w wid tf τ p) ∨
      OtherAdvanceSlot nodes w wid i W heap tf raw p after)

theorem EnsureProduction.slots {nodes ctx w wid G old out T final id root}
    (prod : EnsureProduction nodes ctx w wid G old out T final id root) :
    ∃ start, (start = old ∨ (root ∉ old ∧ start = old ++ [root])) ∧ start[id.val]? = some root ∧
      ∀ p ∈ out, p ∈ old ∨ (p = root ∧ InternAt nodes ctx w wid T root) ∨ OrdinaryEnsureSlot nodes ctx w wid G T start out final root p := by
  obtain ⟨start,change,atId,lookup,history⟩ := prod
  refine ⟨start,change,atId,?_⟩
  intro p mem
  by_cases seen : p ∈ start
  · rcases change with rfl | ⟨fresh,rfl⟩
    · exact Or.inl seen
    · exact (List.mem_append.mp seen).imp_right (fun h => Or.inl ⟨List.mem_singleton.mp h,lookup fresh⟩)
  obtain ⟨before,after,t,tf,W,heap,W',heap',i,raw,result,j,prior,slot,context,input,exec,output,
    run,next,frame,turn,miss,lower,atJ,pre,grow⟩ := history.firstTurn seen mem
  have branch := advance_slot_destination turn miss (List.mem_of_getElem? atJ)
  rw [context] at branch
  exact Or.inr (Or.inr ⟨before,after,t,tf,W,heap,W',heap',i,raw,result,j,prior,slot,context,input,
    exec,output,run,grow,miss,lower,atJ,getElem?_of_prefix pre atJ,prior.tablePrefix.trans next,frame,branch⟩)

/-- The complete ensure invocation starts with its returned ID alone on the
stack. Every waiting class has resumed by the time the stack is empty. -/
structure EnsureControl (w : World) (old final : List Place) (T0 Tf : List Key) (id : Usize)
    (raw : Place) : Prop where
  turns : ∃ start, (start = old ∨ (raw ∉ old ∧ start = old ++ [raw])) ∧ start[id.val]? = some raw ∧
    ClassHistory w ⟨[id],start,T0⟩ ⟨[],final,Tf⟩ []
  fixedLeaf : LeafW w raw → RootsFirst w T0 (Place.path raw) → Tf = T0

/-- The first turn of a fixed-leaf ensure that allocated index `j`. The two
possible producers are a pop of a decided leaf and a suspended class walk. -/
def FixedTurnSlot (w : World) (T : List Key) (j : Nat) (π : Place) : Prop :=
  ∃ (before after : ClassStack) (i : Usize) (event : Option Key),
    before.table = T ∧ before.leaf w i ∧ ClassTurn w i before after event ∧
    (after.stack.length < before.stack.length ∨ event.isSome) ∧
    before.places.length ≤ j ∧ after.places[j]? = some π

/-- A suspended turn can only add the class walk's own physical operands.
Successful fixed-leaf compute and record installation preserve the slot table. -/
theorem FixedTurnSlot.producer {w A L T j π} (E : Env w A L)
    (fresh : FixedTurnSlot w T j π) :
    FixedWalkSlot w T π := by
  obtain ⟨a,b,i,event,rfl,active,turn,_,outside,slot⟩ := fresh
  obtain ⟨p,atId,leaf,fixed,_⟩ := active
  have absent {old out : List Place} (pre : old <+: out) (unique : out.Nodup)
      (beyond : old.length ≤ j) (atJ : out[j]? = some π) : π ∉ old := by
    intro mem
    obtain ⟨k,atK⟩ := List.getElem?_of_mem mem
    have eq := (unique.getElem?_inj (List.getElem?_eq_some_iff.mp atJ).1).mp
      (atJ.trans (getElem?_of_prefix pre atK).symm)
    have lt := (List.getElem?_eq_some_iff.mp atK).1
    omega
  cases turn with
  | pop unique atP grown stable growth =>
    cases Option.some.inj (atId.symm.trans atP)
    exact (growth leaf fixed _ (List.mem_of_getElem? slot)).resolve_left (absent grown unique outside slot)
  | walk trace grown first wait atNeed guard =>
    have input := trace.slots
    cases Option.some.inj ((getElem?_of_prefix input.1 atId).symm.trans input.2)
    obtain ⟨rfl,rfl⟩ := trace.of_rootsFirst fixed
    have noOld := absent (input.1.trans grown) wait.distinct outside slot
    rcases wait.growth.fixedSlots E fixed first wait.site _ (List.mem_of_getElem? slot) with prior | here
    · exact (trace.fixedSlots E fixed _ prior).resolve_left noOld
    · exact here
  | needs more atP grown sources other =>
    cases Option.some.inj (atId.symm.trans atP)
    exact (other leaf fixed).elim

theorem ClassHistory.fixedSlot {w A L start now frames} (E : Env w A L)
    (history : ClassHistory w start now frames) (guard : start.guarded w none)
    {j : Nat} {π : Place} (fresh : start.places.length ≤ j) (slot : now.places[j]? = some π) :
    FixedTurnSlot w start.table j π := by
  induction history with
  | start => exact (Nat.not_lt_of_ge fresh (List.getElem?_eq_some_iff.mp slot).1).elim
  | @next a b frames i event past active turn ih =>
    obtain ⟨stable,all,_⟩ := past.interval.stable E guard
    have leaf := all i active
    obtain ⟨_,_,pre⟩ := turn.guarded E all leaf
    by_cases earlier : j < a.places.length
    · have old := List.getElem?_eq_getElem earlier
      exact ih (old.trans ((getElem?_of_prefix pre old).symm.trans slot))
    · refine ⟨a,b,i,event,stable,leaf,turn,?_,Nat.le_of_not_gt earlier,slot⟩
      cases turn with
      | pop => exact .inl (by simp)
      | walk => exact .inr rfl
      | needs more atId grown sources other =>
        obtain ⟨_,atLeaf,decided,fixed,_⟩ := leaf
        cases Option.some.inj (atLeaf.symm.trans atId)
        exact (other decided fixed).elim

/-- The initial lookup of an occupied retry operand preserves the complete slot table. -/
theorem EnsureControl.occupiedHistory {w old out T Tf id raw}
    (control : EnsureControl w old out T Tf id raw) (present : raw ∈ old) :
    old[id.val]? = some raw ∧ ClassHistory w ⟨[id],old,T⟩ ⟨[],out,Tf⟩ [] := by
  obtain ⟨start,change,atId,history⟩ := control.turns
  obtain rfl : start = old := change.resolve_right (fun added => added.1 present)
  exact ⟨atId,history⟩

theorem fixedLeafGuard {w} {id : Usize} {old : List Place} {T raw} (slot : old[id.val]? = some raw)
    (leaf : LeafW w raw) (fixed : RootsFirst w T (Place.path raw)) :
    ClassStack.guarded w ⟨[id],old,T⟩ none := by
  intro i mem
  cases List.mem_singleton.mp mem
  exact ⟨raw,slot,leaf,fixed,fun _ eq => nomatch eq⟩

theorem EnsureControl.reservation {w A L old out T Tf id raw G ids root}
    (control : EnsureControl w old out T Tf id raw) (E : Env w A L) (present : raw ∈ old)
    (leaf : LeafW w raw) (fixed : RootsFirst w T (Place.path raw))
    (reserved : PrefixSlots G ids (ins w T root) old) :
    PrefixSlots G ids (ins w Tf root) old ∧ ∀ (i : Nat) p, old[i]? = some p → out[i]? = some p := by
  obtain ⟨atId,history⟩ := control.occupiedHistory present
  exact history.interval.reservation E (fixedLeafGuard atId leaf fixed) reserved

theorem EnsureControl.fixedSlot {w A L old out T Tf id raw}
    (control : EnsureControl w old out T Tf id raw) (E : Env w A L)
    (present : raw ∈ old) (leaf : LeafW w raw) (fixed : RootsFirst w T (Place.path raw))
    {j : Nat} {π : Place} (fresh : old.length ≤ j) (slot : out[j]? = some π) :
    FixedTurnSlot w T j π := by
  obtain ⟨atId,history⟩ := control.occupiedHistory present
  exact history.fixedSlot E (fixedLeafGuard atId leaf fixed) fresh slot

/-- Each iteration retains the actual stack transitions since the initial ID
was pushed. A nested class lookup can therefore use its own suspension as
the start of a protected interval. -/
def classRoom (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (SD : Place → List Place → Prop)
    (start : ClassStack) (root : Place) (ctx : eval.context.Ctx) (wid : Bool) (G : List Key → Prop) : ERoom := fun W heap st ps T e =>
  ledgerRm nodes P A N U heapB w SD W heap st ps T e ∧
  (∃ frames, ClassHistory w start ⟨st,ps,T⟩ frames) ∧
  EnsureAllocations nodes ctx w wid G root start.table start.places T ps ∧
  ∀ i ∈ st, ∃ p, ps[i.val]? = some p ∧ OperandFrame w root T p (W.canon.val[i.val]? = some (some i))

/-- Keep the existing room predicate available for every turn, together
with equality of both global memo buffers to their values on entry. -/
def memoRoom (initial : eval.query.world.World) (room : ERoom) : ERoom :=
  fun W heap st ps T e => MemoKeep initial W ∧ room W heap st ps T e

/-- The caller at the start of ensure pays its actual descendant frames at
every compatible table. The decision can be the one saved on an earlier retry. -/
structure EnsureFunds (U : Univ) (w : World) (G : List Key → Prop) (initial : List Key)
    (root : Place) : Prop where
  start : root ∈ U.slots initial
  canon : ∀ t, initial <+: t → G t → ∀ raw, OperandRoute w root t raw → CanonFunds U w t raw
  compute : ∀ t, initial <+: t → G t → ∀ raw π, OperandRoute w root t raw → Done w t raw π →
    U.runAt t π ∧ ∀ q, OperandNeed w π q → q ∈ U.slots t

def PaidComp (U : Univ) (w : World) (A : Annotations) (G : List Key → Prop)
    (Ask : List Key → Place → Prop) (root : Place) (t : List Key) (π : Place) : Prop :=
  CompP w A Ask root t π ∧ (G t → U.runAt t π ∧ ∀ p, OperandNeed w π p → p ∈ U.slots t)

section Turn

variable {w : World} {A' : Annotations} {L : Limits}
  {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {wid : Bool} {G : List Key → Prop}
  {Ask : List Key → Place → Prop} {D : Finset Place} {π : Place} {W0 : eval.query.world.World}
  {heap1 : eval.heap.Heap} {ps1 : List Place} {T1 : List Key} {a0 : Nat} {id0 : Usize}
  {SD : Place → List Place → Prop}

/-- **A turn of the loop of `ensure` in the ledger** (`ensure_body_spec` with the ledger for the
room): `compute` in the ledger (`ComputeLedger`), the walk in the ledger (`WalkLedger`), the
places on the stack in the universe of the places, and the model and cover of canonicalizing a
place asked for; the room is `4 * S + 2 ≤ Usize.max`. -/
theorem ensure_body_ledger_spec (hn : WfExprs nodes) (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : StaticFits P A N U Dr heapB) (bound : SlotBound P A N U) {Wk : Key → Prop}
    (hC : ComputeLedger nodes P A N U heapB W0.ctx w A' wid SD G (PaidComp U w A' G Ask π))
    (hwalk : CurrentWalk nodes P A N U heapB W0.ctx w wid Wk) (hsite : SiteSpec nodes W0.ctx w)
    (hAskP : ∀ T T' σ, T <+: T' → Ask T σ → Ask T' σ) (hS : AskSteps w A' G Ask)
    (tables : ∀ T, G T → GoodMet w T)
    (hD : ∀ T σ, G T → OnStack w Ask T σ → σ ∈ D)
    (hM : ∀ T ρ, G T → Ask T ρ →
      ∃ H : List Key → Prop, CanonModel w wid H ρ ∧ CanonCover nodes P A N U w Wk H ρ ∧ H T ∧
        ∀ T', H T' → G T')
    (fund : EnsureFunds U w G T1 π) (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {stack : alloc.vec.Vec Usize}
    {m : Nat × Nat × Nat}
    (hx : EnsInv nodes w A' wid G Ask D π (memoRoom W0 (classRoom nodes P A N U heapB w SD ⟨[id0],ps1,T1⟩ π W0.ctx wid G)) W0 heap1 ps1 T1 a0 id0
      (W, heap, stack) m) :
    eval.query.world.World.ensure_loop0.body W heap stack ⦃ y =>
      EnsureTurn (ledgerCheck P A N) (W,heap,stack) y ∧
      match y with
      | .done z => ∃ (W' : eval.query.world.World) (heap' : eval.heap.Heap) (ps : List Place)
          (T : List Key) (aw : Nat → Nat) (e : Nat), z = tup W' heap' ∧
          EInv nodes w A' wid G Ask D π (memoRoom W0 (classRoom nodes P A N U heapB w SD ⟨[id0],ps1,T1⟩ π W0.ctx wid G)) W0 heap1 ps1 T1 a0 W' heap'
            [] ps T aw e ∧
          W'.finished.val[id0.val]? = some true
      | .cont x' => ∃ m', EnsInv nodes w A' wid G Ask D π (memoRoom W0 (classRoom nodes P A N U heapB w SD ⟨[id0],ps1,T1⟩ π W0.ctx wid G)) W0 heap1
          ps1 T1 a0 id0 x' m' ∧ Lex3 m' m ⦄ := by
  have hroom4 : 4 * S P A N + 2 ≤ Usize.max := by omega
  obtain ⟨st, ps, T, aw, e, hst, I, hbot, rfl⟩ := hx
  dsimp only at hst I hbot
  have charges : (ledgerCheck P A N).heap heap ∧ (ledgerCheck P A N).stack stack.val := by
    obtain ⟨rs,ob,eg,ledger,-⟩ := I.room.2.1
    have slots := (RoomLedger.length_le_card ledger.psNodup ledger.places).trans (bound T)
    have size := nodup_lt_length_le I.nodup (n := ps.length) fun i hi => by
      obtain ⟨σ,found,-⟩ := I.entries i hi
      exact (List.getElem?_eq_some_iff.mp found).1
    rw [hst]
    exact ⟨ledgerHeap ledger I.wf I.cs (hf.current bound T).toStaticFits,I.nodup,size.trans slots⟩
  unfold eval.query.world.World.ensure_loop0.body
  rcases List.eq_nil_or_concat st with rfl | ⟨st0, t, rfl⟩
  · -- the stack is empty: the entry is finished
    have hb : alloc.vec.Vec.is_empty stack = ok true := by
      simp [alloc.vec.Vec.is_empty, hst]
    rw [hb, bind_ok]
    simp only [↓reduceIte, spec_ok]
    rcases hbot with h | ⟨-, hf⟩
    · simp at h
    · exact ⟨⟨charges.1,charges.2,hst,rfl⟩,W, heap, ps, T, aw, e, rfl, I, hf⟩
  · simp only [List.concat_eq_append] at hst I hbot
    obtain ⟨memo,-,⟨frames,history⟩,allocations,framesAt⟩ := I.room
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
    have het : Entry w A' Ask W ps T π t.val := I.entries t (by simp)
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
      have hwait : WaitLe w A' { W with waiting := W.waiting.set t true } ps ρ := by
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
      obtain ⟨parent,atParent,active⟩ := framesAt t (by simp)
      rw [hρ] at atParent
      cases atParent
      have hMa : ({ W with waiting := W.waiting.set t true } : eval.query.world.World).canon.val[t.val]? =
          some none → ∃ H : List Key → Prop, CanonModel w wid H ρ ∧
            CanonCover nodes P A N U w Wk H ρ ∧ H T ∧ (∀ T', H T' → G T') ∧
            ∀ tf, T <+: tf → H tf → CanonFunds U w tf ρ := by
        intro hcn
        obtain ⟨σ, hσ, -, hor⟩ := I.entries t (by simp)
        rw [hρ] at hσ
        cases hσ
        rcases hor with ha | ⟨-, -, -, c, hc, -⟩
        · obtain ⟨H,model,cover,run,inc⟩ := hM T ρ I.good ha
          refine ⟨H,model,cover,run,inc,fun tf pre ok => ?_⟩
          apply fund.canon tf (allocations.tablePrefix.trans pre) (inc tf ok)
          exact (active.resolve_right (fun ⟨_,_,_,self⟩ => by
            change W.canon.val[t.val]? = _ at hcn
            rw [self] at hcn
            cases hcn)).extend pre
        · change W.canon.val[t.val]? = _ at hcn
          rw [hc] at hcn
          cases hcn
      have hPa : ∀ T', T <+: T' → Done w T' ρ ρ → PaidComp U w A' G Ask π T' ρ := by
        intro T' hT' hd'
        refine ⟨?_,fun run => ?_⟩
        case refine_2 =>
          have pay := fund.compute T' (allocations.tablePrefix.trans hT') run
          rcases active with path | ⟨q,path,decision,_⟩
          · exact pay _ _ (path.extend hT') hd'
          · exact pay _ _ (path.extend hT') (done_prefix hT' decision)
        obtain ⟨σ, hσ, -, hor⟩ := I.entries t (by simp)
        rw [hρ] at hσ
        cases hσ
        rcases hor with ha | ⟨ρ', ha, hd, -⟩
        · exact ⟨hρπ, ρ, hAskP _ _ _ hT' ha, hd'⟩
        · exact ⟨hρπ, ρ', hAskP _ _ _ hT' ha, done_prefix hT' hd⟩
      have hC' : ComputeLedger nodes P A N U heapB W.ctx w A' wid SD G (PaidComp U w A' G Ask π) := by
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
      obtain ⟨rs0, ob0, eg0, hL0, hD0, hF0, hgh0, hf20⟩ := I.room.2.1
      have hWL0 : WorldLedger nodes P A N (U.current T) heapB heap { W with waiting := W.waiting.set t true } w
          wid ps T rs0 ob0 :=
        ⟨worldRep_waiting I.rep (by rw [hv0v, List.length_set]; exact I.rep.waitingLen)
          (by rw [hv0v]; exact waitFlag_set hwtl (Or.inl rfl)),
          ledger_world hL0 rfl rfl hL0.places hL0.psNodup, hD0, hF0⟩
      have hghW : GhostInv nodes SD w heap { W with waiting := W.waiting.set t true } ps rs0 eg0
          (fun _ => False) :=
        ghost_waiting hgh0 _ (fun i _ _ _ _ hi => by rw [hv0v]; exact set_true_of _ hi)
      have heg0 : EgFin W ps eg0 ρ := egFin_top hgh0 hf20 I.nodup hρ hfb
      have hent : ∀ a ∈ st0 ++ [t], a.val < ps.length := fun a ha => by
        obtain ⟨σ, hσ, -⟩ := I.entries a ha
        exact (List.getElem?_eq_some_iff.mp hσ).1
      have hat : ∀ a ∈ st0, a ≠ t := fun a ha e => by
        subst e
        exact (List.nodup_append.mp I.nodup).2.2 a ha a List.mem_cons_self rfl
      obtain ⟨⟨r,Wy,heapy⟩,call,hpost⟩ := spec_imp_exists (advance_ledger_spec hn E h64 hf bound (ρ := ρ) hC'
        (W := { W with waiting := W.waiting.set t true }) (heap := heap) (ps := ps) (T := T) hPa
        (by show CurrentWalk nodes P A N U heapB W.ctx w wid Wk; rw [I.ctx]; exact hwalk)
        (by show RequestRep heap W.ctx.request w.ctx.req; rw [I.ctx]; exact I.req)
        (by show SiteSpec nodes W.ctx w; rw [I.ctx]; exact hsite)
        I.wf I.cs hWL0 hghW heg0 I.good tables hρ hMa hwait I.wanted hwt1 hask hroom)
      simp only [call,bind_ok,Std.uncurry_apply_pair]
      obtain ⟨physical,wantedBound,hext, hwfy, hcsy, hctxy, memoY, hk, hrk, hak, psy, Ty, rsy, oby, hpy, hTy, stable, hGy, produced, hLy, eg',
        hghy, heqy, hres⟩ := hpost
      have keptY : MemoKeep W0 Wy := memo.trans memoY
      have hrepy := hLy.rep
      have frameAt : OperandFrame w π Ty ρ (W.canon.val[t.val]? = some (some t)) := by
        obtain ⟨p,hp,frame⟩ := framesAt t (by simp)
        cases Option.some.inj (hp.symm.trans hρ)
        exact frame.extend hTy id
      have oldFrame (u : Usize) (hu : u ∈ st0 ++ [t]) :
          ∃ p, psy[u.val]? = some p ∧ OperandFrame w π Ty p (Wy.canon.val[u.val]? = some (some u)) := by
        obtain ⟨p,slot,frame⟩ := framesAt u hu
        exact ⟨p,getElem?_of_prefix hpy slot,frame.extend hTy (hk.2.1 _ _)⟩
      have nextAlloc : EnsureAllocations nodes W0.ctx w wid G π T1 ps1 Ty psy := allocations.advance (W := { W with waiting := W.waiting.set t true }) hρ I.ctx hWL0.rep call hrepy hpy hTy hGy frameAt produced
      have hwy : ∃ k, Wy.waiting.val = (W.waiting.set t true).val ++ List.replicate k false :=
        hk.2.2.1
      cases r with
      | Ok u =>
        obtain ⟨hwant, hfy, growth⟩ := hres
        dsimp only
        obtain ⟨kw, hkw⟩ := hwy
        have hwy1 : Wy.waiting.val[t.val]? = some true := by
          rw [hkw, List.getElem?_append_left (by rw [hv0v, List.length_set]; exact hwtl), hv0v]
          exact List.getElem?_set_self hwtl
        step with index_mut_usize_spec' hwy1 as ⟨q3, hq3⟩
        subst hq3
        refine spec_bind (with_call (hrsz stack rfl)) ?_
        rintro s ⟨resize,hs⟩
        refine (spec_ok _).mpr ?_
        have hwyw : ∀ i : Nat, i ≠ t.val → Wy.waiting.val[i]? = some true →
            W.waiting.val[i]? = some true := fun i hi h => by
          rcases (flags_pad (X := Wy.waiting.val) hwtl (by rw [hkw, hv0v]) i).mp h with h | h
          · exact absurd h hi
          · exact h
        have hvf : (Wy.waiting.set t false).val = Wy.waiting.val.set t.val false := by simp
        have hRy : ledgerRm nodes P A N U heapB w SD { Wy with waiting := Wy.waiting.set t false } heapy
            st0 psy Ty (e + 1) :=
          ⟨rsy, oby, eg', ledger_world hLy.ledger rfl rfl hLy.ledger.places hLy.ledger.psNodup, hLy.mat, hLy.fams,
            ghost_waiting hghy _ (fun i _ _ hfi _ hwi => by
              have hit : i ≠ t.val := fun e => by subst e; rw [hfy] at hfi; cases hfi
              rw [hvf, List.getElem?_set_ne (Ne.symm hit)]; exact hwi),
            fact2_pop hf20 I.nodup I.rep.table.2.1 hpy hent (fun i h => hk.1 i h)
              (fun a ha h => by
                have hne : a.val ≠ t.val := fun e => hat a ha (usize_ext e)
                change (Wy.waiting.set t false).val[a.val]? = some true at h
                rw [hvf, List.getElem?_set_ne (Ne.symm hne)] at h
                exact hwyw a.val hne h)
              (fun a ha h => fin_false_back (fun i h => hk.1 i h)
                (by rw [I.rep.finishedLen]; exact hent a (List.mem_append_left _ ha)) h)
              hfy hρ heqy⟩
        obtain ⟨J, hlex⟩ := turn_ok hAskP hD I hfb hv0v hext hwfy hcsy hctxy hk hpy hTy hGy hrepy
          hwant hfy hak hrk (v := Wy.waiting.set t false) (by simp) ⟨keptY,hRy,⟨_,history.next (i := t) (by simp) (.pop hrepy.table.2.1 hρ hpy stable growth)⟩,nextAlloc,fun u hu => oldFrame u (List.mem_append_left _ hu)⟩
        exact ⟨⟨charges.1,charges.2,i,t,_,hi,hti,call,physical,s,resize,
          by change s.val = stack.val.take i.val; rw [hs,hst,hiv']; simp,rfl⟩,_, ⟨st0, psy, Ty, aw, e + 1, hs, J, bot_pop hbot hfy, rfl⟩,
          by rw [List.concat_eq_append]; exact hlex⟩
      | Err q =>
        obtain ⟨σq, hσq, hunf, hsubq, hfo, hcase⟩ := hres
        dsimp only
        obtain ⟨kw, hkw⟩ := hwy
        have hflags := flags_err hv0v hwtl hkw
        have hcanWy : ∀ (i : Nat) (j : Usize), W.canon.val[i]? = some (some j) →
            Wy.canon.val[i]? = some (some j) := hk.2.1
        obtain ⟨hpq, -, hpw⟩ := err_pushable hAskP hS I hρ hk hpy hTy hGy
          (B := Wy.wanted.val.length) (by
            rcases hcase with h | h | ⟨h1, h2, h3⟩
            · obtain ⟨wanted,undecided,cur,s,n,before,trace,_,_,first,walk⟩ := h
              exact Or.inl ⟨wanted,undecided,cur,s,n,trace.loop,first,walk.demand⟩
            · exact Or.inr (Or.inl h)
            · refine Or.inr (Or.inr ⟨h1, h2.1, le_rfl, fun x hx => ?_⟩)
              exact (h3 x hx).imp_right fun ⟨σ, rep, dem, _⟩ => ⟨σ, rep, .read (Record.mayReadOwn_mayRead dem)⟩)
        have wantedSlot (x : eval.outcome.Place) (hx : x ∈ Wy.wanted.val) :
            ∃ σ, PlaceRep nodes heapy x σ ∧ MayReadOwn w ρ σ ∧ σ ∈ psy := by
          have empty : W.wanted.val = [] := I.wanted
          rcases hcase with ⟨same, _⟩ | ⟨same, _⟩ | ⟨_, _, wanted⟩
          · rw [same] at hx
            exact (List.not_mem_nil (empty ▸ hx)).elim
          · rw [same] at hx
            exact (List.not_mem_nil (empty ▸ hx)).elim
          · rcases wanted x hx with old | ⟨σ, rep, own, mem⟩
            · exact (List.not_mem_nil (empty ▸ old)).elim
            · exact ⟨σ, rep, own, mem⟩
        have hnw : ∀ σ, Pushable w A' Ask Wy psy Ty t.val ρ σ →
            ∀ i : Nat, psy[i]? = some σ → Wy.waiting.val[i]? ≠ some true :=
          fun σ hσ => pushable_notWaiting I hρ (fun i hi h => ((hflags.1 i hi).mp h)) hcanWy hpy
            hrepy.table.2.1 hσ
        step with with_call (alloc.slice.Slice.to_vec_spec eval.outcome.Place.Insts.CoreCloneClone
          (alloc.vec.Vec.deref Wy.wanted) (fun x _ => rfl)) as
          ⟨more, copy, hmore⟩
        have hmv : more.val = Wy.wanted.val := by
          have := congrArg Slice.val hmore
          simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using this.symm
        have hml : (alloc.vec.Vec.len more).val = Wy.wanted.val.length := by
          rw [← hmv]; simp
        have hsn : stack.val.Nodup := by rw [hst]; exact I.nodup
        have hsl : ∀ u ∈ stack.val, u.val < psy.length := by
          intro u hu
          rw [hst] at hu
          obtain ⟨σ, hσ, -⟩ := I.entries u hu
          exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hσ).1 hpy.length_le
        step with push_loop_ledger_spec (W1 := { Wy with wanted := alloc.vec.Vec.new eval.outcome.Place })
          (hf.current bound Ty) hn hwfy (worldLedger_wanted hLy _) more
          (fun σ => Pushable w A' Ask Wy psy Ty t.val ρ σ ∧ MayReadOwn w ρ σ)
          (by
            intro x hx
            rw [hmv] at hx
            obtain ⟨σ, hσ, hpσ⟩ := hpw x hx
            obtain ⟨τ, rep, own, slot⟩ := wantedSlot x hx
            cases placeRep_eq rep hσ
            exact ⟨σ, hσ, ⟨hpσ,own⟩, slot, hnw σ hpσ⟩)
          stack hsn hsl (alloc.vec.Vec.len more) (by rw [hml, hmv]) hroom4 as
          ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12,
            x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, W', st', Ls, hx, pushes, hg, hr, kk, hfk,
            h', hst', hsn', hsl', hLs, hLi, hLm⟩
        simp only [tup, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl⟩ := hx
        have hklen : (alloc.vec.Vec.len more).val = Wy.wanted.val.length := hml
        have hnwq : ∀ i : Nat, psy[i]? = some σq → W'.waiting.val[i]? ≠ some true :=
          notWaiting_grown hg hrepy.waitingLen (List.prefix_refl _) (hnw σq hpq)
        have occupied : σq ∈ psy := by
          rcases hcase with ⟨_,_,_,_,_,_,_,_,_,_,suspended⟩ | decided | computed
          · exact suspended.waiting.mem
          · obtain ⟨_,_,_,j,slot,_⟩ := decided
            exact List.mem_of_getElem? slot
          · exact hunf.mem
        refine spec_bind (with_call (push_need_indexed (hf.current bound Ty) hn hwfy h' hσq occupied hnwq hsn' hsl' hroom4)) ?_
        rintro ⟨Wf, stack2⟩ ⟨push,iq, hiq, hLf, hpad, hstf, -, -⟩
        have hrepf := hLf.rep
        obtain ⟨pctx, pwant, -, pren, pcan, ⟨kf, hkf⟩, ⟨kw2, hkw2⟩⟩ :=
          push_facts hg hr ⟨kk, hfk⟩ hpad
        have hfinWy : Wf.finished.val = Wy.finished.val ++ List.replicate kf false := hkf
        have hwaitWf : Wf.waiting.val = (W.waiting.set t true).val ++ List.replicate (kw + kw2) false := by
          rw [hkw2, show ({ Wy with wanted := alloc.vec.Vec.new eval.outcome.Place } :
            eval.query.world.World).waiting = Wy.waiting from rfl, hkw, List.append_assoc,
            List.replicate_add]
        have hN : ∀ u ∈ Ls ++ [iq], ∃ σ, psy[u.val]? = some σ ∧
            Pushable w A' Ask Wy psy Ty t.val ρ σ := by
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · obtain ⟨σ, hσ, _, hσu⟩ := hLi u hu
            exact ⟨σ, hσu, hσ⟩
          · rw [List.mem_singleton] at hu
            subst hu
            exact ⟨σq, hiq, hpq⟩
        have hkyf : ∀ S : Nat → Prop, AskedKeep Wy Wf S := fun S =>
          askedKeep_trans (W' := { Wy with wanted := alloc.vec.Vec.new eval.outcome.Place })
            (askedKeep_same rfl S) (askedKeep_trans (askedKeep_grown hg S) (askedKeep_padded hpad S))
        have htly : t.val < Wy.asked.val.length := by
          rw [hrepy.askedLen]; exact lt_of_lt_of_le htl hpy.length_le
        have haskt : ∀ v : alloc.vec.Vec eval.outcome.Place, Wf.asked.val[t.val]? = some v →
            ∀ p ∈ v.val, ∃ (ρ' : Place) (j : Nat), PlaceRep nodes heapy p ρ' ∧ psy[j]? = some ρ' ∧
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
              exact ⟨σ, u.val, hσ, hσu,
                Or.inr ⟨u, List.mem_append_left _ hu, rfl⟩⟩
          · exact ⟨ρ', j, h1, getElem?_of_prefix (List.prefix_refl _) h2, Or.inl (fin_of_pad hfinWy j h3)⟩
        have hrkyf : RecKeep Wy Wf := fun i r hi hr =>
          (keepsR_padded hpad).2.1 i r ((keeps_grown hg).1 i hi) ((keepsR_grown hg).2.1 i r hi hr)
        have hghf : GhostInv nodes SD w heapy Wf psy rsy eg' (fun _ => False) :=
          ghost_keep hghy hrepy hrepf (heapExtends_refl _) (List.prefix_refl _)
            (fun i h => fin_of_pad hfinWy i h) ⟨kw2, hkw2⟩ (hkyf _) (fun _ h => h)
            (fun _ _ => rfl) (fun _ _ => rfl)
        have hnwf : ∀ u ∈ Ls ++ [iq], Wf.waiting.val[u.val]? ≠ some true := by
          intro u hu hwu
          obtain ⟨σ, hσ, hpσ⟩ := hN u hu
          have hwy : Wy.waiting.val[u.val]? = some true := true_of_pad hkw2 hwu
          have hul : u.val < psy.length := by
            rw [← hrepy.waitingLen]; exact (List.getElem?_eq_some_iff.mp hwy).1
          obtain ⟨σ', hσ'⟩ : ∃ σ', psy[u.val]? = some σ' := ⟨_, List.getElem?_eq_getElem hul⟩
          have e : σ' = σ := Option.some.inj ((getElem?_of_prefix (List.prefix_refl _) hσ').symm.trans hσ)
          subst e
          exact hnw σ' hpσ u.val hσ' hwy
        have hf2f : Fact2 Wf psy ((Ls ++ [iq]).foldl pushTop (st0 ++ [t])) eg' :=
          fact2_push hf20 I.nodup I.rep.table.2.1 hpy hent
            (fun i h => fin_of_pad hfinWy i (hk.1 i h))
            (fun a ha h => by
              have hne : a.val ≠ t.val := fun e => hat a ha (usize_ext e)
              rcases (flags_pad hwtl (by rw [hwaitWf, hv0v]) a.val).mp h with h | h
              · exact absurd h hne
              · exact h)
            (fun a ha h => fin_false_back (fun i h => fin_of_pad hfinWy i (hk.1 i h))
              (by rw [I.rep.finishedLen]; exact hent a (List.mem_append_left _ ha)) h)
            hρ heg0 heqy hsubq Ls iq hiq hnwf
        let pushed := Ls ++ [iq]
        have move : ∃ event, ClassTurn w t ⟨st0 ++ [t],ps,T⟩ ⟨pushed.foldl pushTop (st0 ++ [t]),psy,Ty⟩ event ∧
            ∀ u ∈ pushed, ∃ p, psy[u.val]? = some p ∧ OperandFrame w π Ty p (Wy.canon.val[u.val]? = some (some u)) := by
          have alone (same : Wy.wanted = W.wanted) : Ls = [] := by
            apply List.length_eq_zero_iff.mp
            have empty : Wy.wanted.val = [] := same ▸ I.wanted
            exact (hLs.trans hml).trans (congrArg List.length empty)
          rcases hcase with ⟨same,undecided,cur,s,n,before,trace,grown,_,first,walk⟩ | decided | computed
          · have req := frameAt.resolve_right (fun ⟨_,_,_,self⟩ => by rw [self] at undecided; cases undecided)
            have nil := alone same
            simp only [pushed,nil,List.nil_append,List.foldl_cons,List.foldl_nil,List.mem_singleton]
            exact ⟨_,.walk trace grown first walk hiq (classWait_guard E (fun mem => hat t mem rfl)
              (tables Ty hGy) trace grown first walk hiq),fun u eq => eq ▸ ⟨_,hiq,.inl (.walk req trace.loop first walk.site walk.demand)⟩⟩
          · obtain ⟨same,done,diff,j,atJ,toJ,atSelf⟩ := decided
            have equal := id_eq_of_place hrepy.table.2.1 hiq atJ
            subst j
            have req := frameAt.resolve_right (fun ⟨_,_,_,self⟩ => by
              have eq := Option.some.inj (Option.some.inj ((hk.2.1 _ _ self).symm.trans toJ))
              cases eq
              exact diff (Option.some.inj (hiq.symm.trans (getElem?_of_prefix hpy hρ))))
            have nil := alone same
            have lastId (u : Usize) (hu : u ∈ pushed) : u = iq := by simpa [pushed,nil] using hu
            refine ⟨_,.needs _ hρ hpy (fun u hu => lastId u hu ▸ ⟨_,hiq,.inl ⟨done,diff⟩⟩) ?_,
              fun u hu => lastId u hu ▸ ⟨_,hiq,.inr ⟨_,req,done,atSelf⟩⟩⟩
            intro leaf fixed
            exact diff (loop_fixed done.choose_spec.1 (fun n root _ => firstMet_find ((rootsFirst_prefix hTy fixed) n root)))
          · obtain ⟨done,need,_⟩ := computed
            have child (u : Usize) (hu : u ∈ pushed) : ∃ p, psy[u.val]? = some p ∧ DemE w ρ p ∧ OperandNeed w ρ p := by
              rcases List.mem_append.mp hu with hm | last
              · obtain ⟨p,_,own,slot⟩ := hLi u hm
                exact ⟨_,slot,.inl (.read (Record.mayReadOwn_mayRead own)),.inl (.read own)⟩
              · cases List.mem_singleton.mp last
                exact ⟨_,hiq,need⟩
            refine ⟨_,.needs _ hρ hpy (fun u hu => ?_) (fun leaf _ => leaf_no_compute_need leaf need.1),fun u hu => ?_⟩
            · obtain ⟨p,slot,demand,operand⟩ := child u hu
              exact ⟨p,slot,.inr ⟨done,operand⟩⟩
            · obtain ⟨p,slot,demand,operand⟩ := child u hu
              refine ⟨p,slot,.inl ?_⟩
              rcases frameAt with req | ⟨raw,req,fromRaw,_⟩
              · exact .compute req done demand operand
              · exact .compute req fromRaw demand operand
        obtain ⟨event,turn,newFrame⟩ := move
        have framesAfter (u : Usize) (hu : u ∈ pushed.foldl pushTop (st0 ++ [t])) :
            ∃ p, psy[u.val]? = some p ∧ OperandFrame w π Ty p (Wf.canon.val[u.val]? = some (some u)) := by
          obtain ⟨p,slot,origin⟩ := (mem_foldl_pushTop _ _ _ hu).elim (newFrame u) (oldFrame u)
          exact ⟨p,slot,origin.extend (List.prefix_refl _) (canon_of_prefix pcan _ _)⟩
        obtain ⟨J, hlex, hhead⟩ := turn_err hAskP hD I hρ (Wy := Wy) (Wf := Wf) hext hwfy hcsy
          (pctx.trans hctxy)
          (fun i h => fin_of_pad hfinWy i (hk.1 i h)) hcanWy
          (fun i j h => canon_of_prefix pcan i j h)
          (flags_pad hwtl (by rw [hwaitWf, hv0v])) (by rw [pwant]; rfl) hpy (List.prefix_refl _) hTy hGy
          hrepf (S' := (Ls ++ [iq]).foldl pushTop (st0 ++ [t]))
          (foldl_pushTop (st0 ++ [t]) I.nodup (Ls ++ [iq])) hN hiq
          (notFin_pad hunf hrepy.finishedLen (List.prefix_refl _) hfinWy)
          ⟨(keptY.trans (keepsR_grown hg).2.2).trans (keepsR_padded hpad).2.2,
            ledgerRm_of hLf hghf hf2f _,⟨_,history.next (i := t) (by simp) turn⟩,nextAlloc,framesAfter⟩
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
        refine (spec_ok _).mpr ?_
        exact ⟨⟨charges.1,charges.2,i,t,_,hi,hti,call,physical,more,W',x22,iq,copy,hmv,
          by rw [hmv]; exact wantedBound,pushes,push,
          hpad,hstf,rfl⟩,_, ⟨(Ls ++ [iq]).foldl pushTop (st0 ++ [t]), psy, Ty, _, e + 1, hst2, J,
          Or.inl hbot2, rfl⟩,
          by rw [List.concat_eq_append]; exact hlex⟩
    · rw [advance_finished (W := { W with waiting := W.waiting.set t true }) hfb, bind_ok]
      have hw1 : (W.waiting.set t true).val[t.val]? = some true := by
        rw [hv0v]; exact List.getElem?_set_self hwtl
      step with index_mut_usize_spec' hw1 as ⟨q1, hq1⟩
      subst hq1
      refine spec_bind (with_call (hrsz stack rfl)) ?_
      rintro s ⟨resize,hs⟩
      refine (spec_ok _).mpr ?_
      have hv1 : ((W.waiting.set t true).set t false).val = W.waiting.val.set t.val false := by simp
      obtain ⟨rs0, ob0, eg0, hL0, hD0, hF0, hgh0, hf20⟩ := I.room.2.1
      have hR1 : ledgerRm nodes P A N U heapB w SD
          { W with waiting := (W.waiting.set t true).set t false } heap st0 ps T e :=
        ⟨rs0, ob0, eg0, ledger_world hL0 rfl rfl hL0.places hL0.psNodup, hD0, hF0,
          ghost_waiting hgh0 _ (fun i _ _ hfi _ hwi => by
            have hit : i ≠ t.val := fun e => by subst e; rw [hfb] at hfi; cases hfi
            rw [hv1, List.getElem?_set_ne (Ne.symm hit)]; exact hwi),
          fact2_pop hf20 I.nodup I.rep.table.2.1 (List.prefix_refl ps)
            (fun a ha => by
              obtain ⟨σ, hσ, -⟩ := I.entries a ha
              exact (List.getElem?_eq_some_iff.mp hσ).1)
            (fun i h => h)
            (fun a ha h => by
              have hne : a.val ≠ t.val := fun e =>
                (List.nodup_append.mp I.nodup).2.2 a ha t List.mem_cons_self (usize_ext e)
              change ((W.waiting.set t true).set t false).val[a.val]? = some true at h
              rw [hv1, List.getElem?_set_ne (Ne.symm hne)] at h
              exact h)
            (fun a ha h => h) hfb hρ (fun _ _ => rfl)⟩
      obtain ⟨J, hlex⟩ := turn_fin I hfb hv1 ⟨memo,hR1,⟨_,history.next (i := t) (by simp) (.pop I.rep.table.2.1 hρ (List.prefix_refl _) (fun _ => rfl) (fun _ _ _ mem => .inl mem))⟩,allocations,fun u hu => framesAt u (List.mem_append_left _ hu)⟩
      exact ⟨⟨charges.1,charges.2,i,t,_,hi,hti,advance_finished hfb,.hit hfb,s,resize,
          by change s.val = stack.val.take i.val; rw [hs,hst,hiv']; simp,rfl⟩,_, ⟨st0, ps, T, aw, e, hs, J, bot_pop hbot hfb, rfl⟩,
        by rw [List.concat_eq_append]; exact hlex⟩

/-- **The loop of `ensure` in the ledger**, from the invariant. -/
theorem ensure_loop_ledger_spec (hn : WfExprs nodes) (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : StaticFits P A N U Dr heapB) (bound : SlotBound P A N U) {Wk : Key → Prop}
    (hC : ComputeLedger nodes P A N U heapB W0.ctx w A' wid SD G (PaidComp U w A' G Ask π))
    (hwalk : CurrentWalk nodes P A N U heapB W0.ctx w wid Wk) (hsite : SiteSpec nodes W0.ctx w)
    (hAskP : ∀ T T' σ, T <+: T' → Ask T σ → Ask T' σ) (hS : AskSteps w A' G Ask)
    (tables : ∀ T, G T → GoodMet w T)
    (hD : ∀ T σ, G T → OnStack w Ask T σ → σ ∈ D)
    (hM : ∀ T ρ, G T → Ask T ρ →
      ∃ H : List Key → Prop, CanonModel w wid H ρ ∧ CanonCover nodes P A N U w Wk H ρ ∧ H T ∧
        ∀ T', H T' → G T')
    (fund : EnsureFunds U w G T1 π) (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {stack : alloc.vec.Vec Usize}
    {m : Nat × Nat × Nat}
    (hx : EnsInv nodes w A' wid G Ask D π (memoRoom W0 (classRoom nodes P A N U heapB w SD ⟨[id0],ps1,T1⟩ π W0.ctx wid G)) W0 heap1 ps1 T1 a0 id0
      (W, heap, stack) m) :
    eval.query.world.World.ensure_loop0 W heap stack ⦃ z =>
      Lemma.Machine.History ensureBody (EnsureTurn (ledgerCheck P A N)) (W,heap,stack) z ∧
      ∃ (W' : eval.query.world.World) (heap' : eval.heap.Heap) (ps : List Place)
          (T : List Key) (aw : Nat → Nat) (e : Nat), z = tup W' heap' ∧
          EInv nodes w A' wid G Ask D π (memoRoom W0 (classRoom nodes P A N U heapB w SD ⟨[id0],ps1,T1⟩ π W0.ctx wid G)) W0 heap1 ps1 T1 a0 W' heap'
            [] ps T aw e ∧
          W'.finished.val[id0.val]? = some true ⦄ := by
  unfold eval.query.world.World.ensure_loop0
  refine historyGhost lex3_wf
    (EnsInv nodes w A' wid G Ask D π (memoRoom W0 (classRoom nodes P A N U heapB w SD ⟨[id0],ps1,T1⟩ π W0.ctx wid G)) W0 heap1 ps1 T1 a0 id0) _ ensureBody (EnsureTurn (ledgerCheck P A N)) (W,heap,stack)
    (fun x d hx => ?_) m hx
  obtain ⟨W, heap, stack⟩ := x
  simp only [ensureBody]
  refine spec_mono (ensure_body_ledger_spec hn E h64 hf bound hC hwalk hsite hAskP hS tables hD hM fund hroom hx) ?_
  intro y hy
  cases y <;> exact hy

end Turn

section Ensure

variable {w : World} {A' : Annotations} {L : Limits}
  {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {wid : Bool} {G : List Key → Prop}
  {Ask : List Key → Place → Prop} {D : Finset Place} {π : Place} {W0 : eval.query.world.World}
  {SD : Place → List Place → Prop}

/-- **`World::ensure` finishes the place asked for, in the ledger**: from a world with its ledger
(`WorldLedger`), whose places waiting are higher than the entry `π` and whose places wanted are
none, `ensure` gives the id of `π`, finished, in a world with its ledger (so its record is exact,
`WorldRep.finished`), with more places under a larger table of `G`; it keeps the finished places,
the decisions, the places waiting and their records, and leaves no place wanted. The room is
`4 * S + 2 ≤ Usize.max`, the same for every entry and every number of turns. -/
theorem ensure_ledger_spec (hn : WfExprs nodes) (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : StaticFits P A N U Dr heapB) (bound : SlotBound P A N U) {Wk : Key → Prop}
    (hC : ComputeLedger nodes P A N U heapB W0.ctx w A' wid SD G (PaidComp U w A' G Ask π))
    (hwalk : CurrentWalk nodes P A N U heapB W0.ctx w wid Wk) (hsite : SiteSpec nodes W0.ctx w)
    (hAskP : ∀ T T' σ, T <+: T' → Ask T σ → Ask T' σ) (hS : AskSteps w A' G Ask)
    (tables : ∀ T, G T → GoodMet w T)
    (hD : ∀ T σ, G T → OnStack w Ask T σ → σ ∈ D)
    (hM : ∀ T ρ, G T → Ask T ρ →
      ∃ H : List Key → Prop, CanonModel w wid H ρ ∧ CanonCover nodes P A N U w Wk H ρ ∧ H T ∧
        ∀ T', H T' → G T')
    {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key} {rs0 : Runs}
    {ob0 : List SObj} (hw : WfHeap nodes heap0) (hcs : CellsSmall heap0)
    (h : WorldLedger nodes P A N (U.current T0) heapB heap0 W0 w wid ps0 T0 rs0 ob0)
    {eg0 : Place → List Place} (hgh : GhostInv nodes SD w heap0 W0 ps0 rs0 eg0 (fun _ => False))
    (hreq : RequestRep heap0 W0.ctx.request w.ctx.req)
    (hG : G T0) {p : eval.outcome.Place} (hp : PlaceRep nodes heap0 p π) (hAsk : Ask T0 π) (fund : EnsureFunds U w G T0 π)
    (hwait : ∀ (i : Nat) (σ : Place), W0.waiting.val[i]? = some true → ps0[i]? = some σ →
      ν w A' π < ν w A' σ)
    (hwant : W0.wanted.val = []) (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max) :
    eval.query.world.World.ensure W0 heap0 p ⦃ r =>
      HeapExtends heap0 r.2.2 ∧ WfHeap nodes r.2.2 ∧ CellsSmall r.2.2 ∧ r.2.1.ctx = W0.ctx ∧
      (MemoKeep W0 r.2.1 ∧ EnsureRun (ledgerCheck P A N) W0 heap0 p r.1 r.2.1 r.2.2) ∧ KeepsW W0 r.2.1 ∧ RecKeep W0 r.2.1 ∧ r.2.1.wanted.val = [] ∧
      ∃ ps T rs ob eg, ps0 <+: ps ∧ T0 <+: T ∧ G T ∧
        EnsureControl w ps0 ps T0 T r.1 π ∧
        EnsureProduction nodes W0.ctx w wid G ps0 ps T0 T r.1 π ∧
        WorldLedger nodes P A N (U.current T) heapB r.2.2 r.2.1 w wid ps T rs ob ∧
        GhostInv nodes SD w r.2.2 r.2.1 ps rs eg (fun _ => False) ∧
        ps[r.1.val]? = some π ∧ r.2.1.finished.val[r.1.val]? = some true ⦄ := by
  unfold eval.query.world.World.ensure
  have reserved : PrefixSlots G (fun t τ => τ ∈ U.slots t) T0 ps0 :=
    fun t pre _ p mem => U.slotsMono T0 t pre (h.ledger.places p mem)
  have capacity := bound T0
  obtain ⟨⟨id0,W1⟩,lookup,ps1,change,hid,rep1,hpad,hpre,budgetSlots⟩ :=
    spec_imp_exists (world_id_prefix_spec hn hw h.rep hp reserved hG
      (fun _ t pre _ => U.slotsMono T0 t pre fund.start) (s := U.slots T0)
      (fun _ mem => mem) (by unfold S at hroom; omega))
  simp only [lookup,bind_ok,Std.uncurry_apply_pair]
  have allocated (fresh : π ∉ ps0) : InternAt nodes W0.ctx w wid T0 π := by
    rcases change with rfl | ⟨_,rfl⟩
    · exact (fresh (List.mem_of_getElem? hid)).elim
    · exact ⟨W0,heap0,ps0,p,id0,W1,rfl,h.rep,hp,lookup,fresh,hid,rep1⟩
  have h1 := worldLedger_padded h rep1 hpad hpre (budgetSlots T0 (List.prefix_refl _) hG)
  step with with_call (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) id0 (by simp; omega)) as ⟨stk, push, hstk⟩
  have hstk' : stk.val = [id0] := by rw [hstk]; rfl
  -- the world after `id`
  have hrk1 := (keepsR_padded hpad).2.1
  have hak1 := askedKeep_padded hpad (fun i => ∀ σ, ps0[i]? = some σ → ¬ False)
  obtain ⟨t1, c1, s1, f1, wt1, a1, rfl, hc1, -, hf1, hwt1, -⟩ := hpad
  set W1 : eval.query.world.World :=
    { W0 with table := t1, canon := c1, swaps := s1, finished := f1, waiting := wt1, asked := a1 }
    with hW1
  have hnours : ∀ i : Nat, ¬ Ours W0 W1 i := by
    rintro i ⟨h1i, h2i⟩
    change wt1.val[i]? = some true at h1i
    rw [hwt1] at h1i
    by_cases hil : i < W0.waiting.val.length
    · rw [List.getElem?_append_left hil] at h1i
      exact h2i h1i
    · rw [List.getElem?_append_right (by omega)] at h1i
      simp [List.getElem?_replicate] at h1i
  have hfin1 : ∀ i : Nat, W0.finished.val[i]? = some true → W1.finished.val[i]? = some true :=
    fun i hi => fin_of_pad hf1 i hi
  have hcan1 : ∀ (i : Nat) (j : Usize), W0.canon.val[i]? = some (some j) →
      W1.canon.val[i]? = some (some j) := fun i j hi => by
    change c1.val[i]? = _
    rw [hc1]
    exact getElem?_of_prefix (List.prefix_append _ _) hi
  have hout1 : ∀ i : Nat, W0.waiting.val[i]? = some true → W1.waiting.val[i]? = some true :=
    fun i hi => fin_of_pad hwt1 i hi
  have I0 : EInv nodes w A' wid G Ask D π (memoRoom W0 (classRoom nodes P A N U heapB w SD ⟨[id0],ps1,T0⟩ π W0.ctx wid G)) W0 heap0 ps1 T0
      (unfinCount D W1 ps1) W1 heap0 [id0] ps1 T0 (fun _ => 0) 0 :=
    ⟨heapExtends_refl heap0, hw, hcs, rfl, hreq, hfin1, hcan1, hout1,
      by rw [h.rep.waitingLen]; exact hpre.length_le, hwant, List.prefix_refl _,
      List.prefix_refl _, hG, h1.rep, fun u hu => by
        rw [List.mem_singleton] at hu
        subst hu
        exact ⟨π, hid, le_rfl, Or.inl hAsk⟩,
      fun i hi => absurd hi (hnours i), outerHigh_mono (by rw [h.rep.waitingLen]) hpre hwait,
      fun i hi => absurd hi (hnours i), le_rfl, unfinCount_le D W1 ps1, Nat.zero_le _,
      ⟨MemoKeep.refl W0,ledgerRm_of h1
        (ghost_keep hgh h.rep h1.rep (heapExtends_refl _) hpre (fun i hi => fin_of_pad hf1 i hi)
          ⟨_, hwt1⟩ hak1 (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl))
        (fun a ha σ _ hwa _ => by
          exfalso
          rw [List.mem_singleton] at ha
          subst ha
          have hw0 : W0.waiting.val[a.val]? = some true := by
            by_contra hno
            exact hnours _ ⟨hwa, hno⟩
          exact lt_irrefl _ (outerHigh_mono (by rw [h.rep.waitingLen]) hpre hwait _ _ hw0 hid)) _,⟨[],.start⟩,.startAt,by
          intro u hu
          cases List.mem_singleton.mp hu
          exact ⟨π,hid,.inl .start⟩⟩,
      fun k hk v hwk => by
        exfalso
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        have hwk' : W1.waiting.val[id0.val]? = some true := hwk
        have hw0 : W0.waiting.val[id0.val]? = some true := by
          by_contra hno
          exact hnours _ ⟨hwk', hno⟩
        exact lt_irrefl _ (outerHigh_mono (by rw [h.rep.waitingLen]) hpre hwait _ _ hw0 hid),
      hrk1, List.nodup_singleton _, fun _ _ h hr => absurd (List.cons.inj h).2.symm hr⟩
  step with ensure_loop_ledger_spec (heap1 := heap0) (ps1 := ps1) (T1 := T0)
    (a0 := unfinCount D W1 ps1) (id0 := id0) hn E h64 hf bound hC hwalk hsite hAskP hS tables hD hM fund hroom
    (W := W1) (heap := heap0) (stack := stk)
    ⟨[id0], ps1, T0, fun _ => 0, 0, hstk', I0, Or.inl rfl, rfl⟩ as
    ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20,
      y21, y22, trace, Wf, heapf, psf, Tf, awf, ef, hz, J, hfinf⟩
  simp only [tup, Prod.mk.injEq] at hz
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩ := hz
  -- no place waits for this `ensure` at the end
  have hiff : ∀ i : Nat, Wf.waiting.val[i]? = some true ↔ W0.waiting.val[i]? = some true := by
    intro i
    constructor
    · intro hi
      by_contra hno
      obtain ⟨p', hp', -⟩ := J.ord i ⟨hi, hno⟩
      simp at hp'
    · exact J.outer i
  have hwpad : Wf.waiting.val = W0.waiting.val ++ List.replicate (psf.length - ps0.length) false :=
    waiting_pad_of_iff (by
      rw [J.rep.waitingLen, h.rep.waitingLen]
      have := (hpre.trans J.psPre).length_le
      omega) hiff
  have hkeep : KeepsW W0 Wf := by
    unfold KeepsW Keeps
    exact ⟨J.fin, J.canon, ⟨psf.length - ps0.length, hwpad⟩, rfl⟩
  obtain ⟨rsf, obf, egf, hLf, hghf, -⟩ := worldLedger_of_rm J.rep J.room.2.1
  obtain ⟨memo,-,⟨frames,history⟩,allocations,_⟩ := J.room
  have stable (leaf : LeafW w π) (fixed : RootsFirst w T0 (Place.path π)) : Tf = T0 := by
    apply (ClassInterval.stable (origin := none) E history.interval ?_).1
    intro i hit
    have eq := List.mem_singleton.mp hit
    subst i
    exact ⟨π,hid,leaf,fixed,fun _ eq => nomatch eq⟩
  have done : frames = [] := by
    cases frames with
    | nil => rfl
    | cons f fs => exact (List.not_mem_nil (history.pending (frame := f) List.mem_cons_self).1).elim
  subst frames
  exact ⟨J.ext, J.wf, J.cs, J.ctx,  memo,⟨W1,stk,lookup,push,hstk',trace⟩, hkeep, J.recs, J.wanted, psf, Tf, rsf, obf, egf,
    hpre.trans J.psPre, J.TPre, J.good, ⟨⟨ps1,change,hid,history⟩,stable⟩, ⟨ps1,change,hid,allocated,allocations⟩, hLf, hghf, getElem?_of_prefix J.psPre hid, hfinf⟩

end Ensure

end Lemma.Link.QueryWorld
