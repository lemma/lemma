module

public import Proofs.QueryRankLate

/-! **Where a value that a rule gives comes from** (`Origin`): it is rigid, the value of a read, an
instance or a list that the rule makes, an element of a list that it read, or a list or a table of such
elements. What holds of the reads and is kept by these ways holds of the value (`Origin.closed`), and so
does what a place is whose expression has the type of a row (`Origin.row`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Late

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family

variable {w : World} {A : Annotations}

/-- The type of a row of the instance of a frame, or of a list of them. -/
def Rowy (T : Ty) : Prop := ∃ dd, T = .elem (.row dd) ∨ T = .list (.row dd)

/-- The expression of the place has no type of a row. -/
def NoRow (P : Program) (A : Annotations) (π : Place) : Prop := ∀ T, Rowy T → ¬ TyAt P A π T

/-- Forcing the thunk gives the value, when the places have the values `S`. -/
def Forced (S : Place → Value → Prop) (t : Thunk) (v : Value) : Prop :=
  t = .ready v ∨ ∃ e Ψ, t = .pending e Ψ ∧ S ⟨Ψ, e⟩ v

/-- A value of a read, or a ready element of a list that was read. -/
def Elt (S : Place → Value → Prop) (v : Value) : Prop :=
  (∃ q, S q v) ∨ ∃ l u ts, S l u ∧ u.asList? = some ts ∧ Thunk.ready v ∈ ts

/-- **Where a value of the place `π` comes from**, when the places that its rule reads have the values
`S`. -/
inductive Origin (P : Program) (A : Annotations) (S : Place → Value → Prop) (π : Place) :
    Value → Prop where
  | rigid {v : Value} (h : v.Rigid) : Origin P A S π v
  | read {r : Place} {v : Value} (h : S r v) (hp : ∀ T, Rowy T → TyAt P A π T → TyAt P A r T) :
      Origin P A S π v
  | self (hn : NoRow P A π) : Origin P A S π (.inst π.frame.instance)
  | apply {f n : Nat} {args : List (Nat × Expr)} (he : π.expr = .apply f n args) (hn : NoRow P A π) :
      Origin P A S π (.inst (.mk f (π.frame.instance.path ++ [.application n] ++
        π.frame.positions.map .position) (args.map fun a => (a.1, Thunk.pending a.2 π.frame))))
  | binder {k : Nat} {t : Thunk} {v : Value} (he : π.expr = .binder k)
      (ht : π.frame.binders[k]? = some t) (hf : Forced S t v) : Origin P A S π v
  | elem {l : Place} {u v : Value} {ts : List Thunk} {t : Thunk} (h : S l u)
      (hv : u.asList? = some ts) (hm : t ∈ ts) (hf : Forced S t v)
      (hp : ∀ dd, TyAt P A π (.elem (.row dd)) → TyAt P A l (.list (.row dd)))
      (hn : ∀ dd, ¬ TyAt P A π (.list (.row dd))) : Origin P A S π v
  | list {es : List Expr} {ty : Elem} (he : π.expr = .list es ty) :
      Origin P A S π (.list (es.map fun e => Thunk.pending e π.frame))
  | map {l b : Expr} {u : Value} {ts : List Thunk} (he : π.expr = .map l b) (h : S ⟨π.frame, l⟩ u)
      (hv : u.asList? = some ts) : Origin P A S π (.list (ts.mapIdx fun j t =>
        Thunk.pending b (π.frame.extend π.expr t (j + 1))))
  | sub {us : List Thunk} (h : ∀ t ∈ us, ∃ r u ts, S r u ∧ u.asList? = some ts ∧ t ∈ ts ∧
      ∀ dd, TyAt P A π (.list (.row dd)) → TyAt P A r (.list (.row dd))) : Origin P A S π (.list us)
  | keyed {rows : List (Instance × List Value)} (hn : NoRow P A π)
      (hi : ∀ r ∈ rows, Elt S (.inst r.1)) (hk : ∀ r ∈ rows, ∀ x ∈ r.2, Elt S x) : Origin P A S π (.keyed rows)

/-! ## What the ways keep -/

/-- A property of values (`V`), of thunks (`T`) and of instances (`I`) that the ways of `Origin` keep at
the place `π`. -/
structure Keeps (S : Place → Value → Prop) (π : Place) (V : Value → Prop) (T : Thunk → Prop)
    (I : Instance → Prop) : Prop where
  rigid : ∀ {v}, v.Rigid → V v
  inst : ∀ {i}, V (.inst i) ↔ I i
  elems : ∀ {v : Value} {ts : List Thunk} {t : Thunk}, V v → v.asList? = some ts → t ∈ ts → T t
  list : ∀ {ts}, (∀ t ∈ ts, T t) → V (.list ts)
  ready : ∀ {v}, T (.ready v) → V v
  keyed : ∀ {rows : List (Instance × List Value)}, (∀ r ∈ rows, I r.1) → (∀ r ∈ rows, ∀ x ∈ r.2, V x) →
    V (.keyed rows)
  self : I π.frame.instance
  part : ∀ {es ty}, π.expr = .list es ty → ∀ e ∈ es, T (.pending e π.frame)
  apply : ∀ {f n args}, π.expr = .apply f n args → I (.mk f (π.frame.instance.path ++ [.application n] ++
    π.frame.positions.map .position) (args.map fun a => (a.1, Thunk.pending a.2 π.frame)))
  body : ∀ {l b : Expr} {u : Value} {ts : List Thunk} {t : Thunk} {j : Nat}, π.expr = .map l b → S ⟨π.frame, l⟩ u → u.asList? = some ts → t ∈ ts → j ≠ 0 →
    T (.pending b (π.frame.extend π.expr t j))
  binder : ∀ {k : Nat} {t : Thunk}, π.expr = .binder k → π.frame.binders[k]? = some t → T t

theorem Origin.closed {P : Program} {S : Place → Value → Prop} {π : Place} {V : Value → Prop}
    {T : Thunk → Prop} {I : Instance → Prop} (K : Keeps S π V T I) (hS : ∀ r x, S r x → V x)
    {v : Value} (h : Origin P A S π v) : V v := by
  have force : ∀ {t x}, T t → Forced S t x → V x := by
    rintro t x ht (rfl | ⟨e, Ψ, rfl, h⟩)
    · exact K.ready ht
    · exact hS _ _ h
  cases h with
  | rigid h => exact K.rigid h
  | read h _ => exact hS _ _ h
  | self => exact K.inst.mpr K.self
  | apply he => exact K.inst.mpr (K.apply he)
  | binder he ht hf => exact force (K.binder he ht) hf
  | elem h hv hm hf => exact force (K.elems (hS _ _ h) hv hm) hf
  | list he =>
    refine K.list fun t ht => ?_
    obtain ⟨e, hm, rfl⟩ := List.mem_map.mp ht
    exact K.part he e hm
  | map he h hv =>
    refine K.list fun t ht => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht
    exact K.body he h hv (List.getElem_mem hi) (Nat.succ_ne_zero i)
  | sub h =>
    refine K.list fun t ht => ?_
    obtain ⟨r, u, ts, h, hv, hm, -⟩ := h t ht
    exact K.elems (hS _ _ h) hv hm
  | keyed _ hi hk =>
    have elt : ∀ {x}, Elt S x → V x := by
      rintro x (⟨q, hq⟩ | ⟨l, u, ts, h, hv, hm⟩)
      · exact hS _ _ hq
      · exact K.ready (K.elems (hS _ _ h) hv hm)
    exact K.keyed (fun r hr => K.inst.mp (elt (hi r hr))) fun r hr x hx => elt (hk r hr x hx)

theorem Forced.mono {S S' : Place → Value → Prop} (h : ∀ r x, S r x → S' r x) {t : Thunk} {v : Value} :
    Forced S t v → Forced S' t v :=
  Or.imp_right fun ⟨e, Ψ, ht, hs⟩ => ⟨e, Ψ, ht, h _ _ hs⟩

theorem Elt.mono {S S' : Place → Value → Prop} (h : ∀ r x, S r x → S' r x) {v : Value} :
    Elt S v → Elt S' v :=
  Or.imp (fun ⟨q, hq⟩ => ⟨q, h _ _ hq⟩) fun ⟨l, u, ts, hs, hv, hm⟩ => ⟨l, u, ts, h _ _ hs, hv, hm⟩

theorem Origin.mono {P : Program} {S S' : Place → Value → Prop} (h : ∀ r x, S r x → S' r x) {π : Place}
    {v : Value} : Origin P A S π v → Origin P A S' π v
  | .rigid hr => .rigid hr
  | .read hs hp => .read (h _ _ hs) hp
  | .self hn => .self hn
  | .apply he hn => .apply he hn
  | .binder he ht hf => .binder he ht (hf.mono h)
  | .elem hs hv hm hf hp hn => .elem (h _ _ hs) hv hm (hf.mono h) hp hn
  | .list he => .list he
  | .map he hs hv => .map he (h _ _ hs) hv
  | .sub hs => .sub fun t ht =>
    let ⟨r, u, ts, hs', hv, hm, hp⟩ := hs t ht
    ⟨r, u, ts, h _ _ hs', hv, hm, hp⟩
  | .keyed hn hi hk => .keyed hn (fun r hr => (hi r hr).mono h) fun r hr x hx => (hk r hr x hx).mono h

/-! ## The types of rows -/

theorem rowy_principal {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (hT : Rowy T)
    (h : Typed P Γ e T) : TypedP P Γ e T := by
  obtain ⟨T', hs, hp⟩ := Typed.principal h
  obtain ⟨dd, rfl | rfl⟩ := hT
  · cases hs with
    | refl => exact hp
    | elem h => cases h; exact hp
  · cases hs with
    | refl => exact hp
    | list h => cases h; exact hp
    | keyedList h => cases h

theorem noRow_of {P : Program} {π : Place} (h : ∀ Γ T, Rowy T → ¬ TypedP P Γ π.expr T) : NoRow P A π := by
  rintro T hT ⟨Γ, -, -, ht⟩
  exact h Γ T hT (rowy_principal hT ht)

/-- A part of an expression that holds no binder, of a type that its scope gives it. -/
theorem tyAt_part {P : Program} {Φ : Frame} {e p : Expr} {T T' : Ty} (hT : Rowy T) (hp : p ∈ e.parts)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (h : TyAt P A ⟨Φ, e⟩ T)
    (ht : ∀ Γ, TypedP P Γ e T → Typed P Γ p T') : TyAt P A ⟨Φ, p⟩ T' := by
  obtain ⟨Γ, ho, hF, ht'⟩ := h
  exact ⟨Γ, .part ho hp hn hg, hF, ht Γ (rowy_principal hT ht')⟩

/-- The list operand of an operator with a body, of a type that its scope gives it. -/
theorem tyAt_operand {P : Program} {Φ : Frame} {e l b : Expr} {T T' : Ty} (hT : Rowy T)
    (hb : e.bodyOp? = some (l, b)) (h : TyAt P A ⟨Φ, e⟩ T)
    (ht : ∀ Γ, TypedP P Γ e T → Typed P Γ l T') : TyAt P A ⟨Φ, l⟩ T' := by
  obtain ⟨Γ, ho, hF, ht'⟩ := h
  exact ⟨Γ, .operand ho hb, hF, ht Γ (rowy_principal hT ht')⟩

/-- A name in a scope of a row is a member of the instance of a type of a row. -/
theorem tyAt_member {w : Ir.World} (H : TS.Hyp w A) {Φ : Frame} {l : Nat} {T : Ty} {D : Definition}
    {m : MemberDecl} (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D)
    (hm : D.member l = some m) (hT : Rowy T) (h : TyAt w.ctx.prog A ⟨Φ, .name l⟩ T) :
    TyAt w.ctx.prog A ⟨Φ.instance.frame l, m.expr⟩ T := by
  obtain ⟨Γ, -, hF, ht⟩ := h
  obtain ⟨-, hi, hd, -⟩ := TS.frameW_inv hF
  obtain ⟨⟨-, hF'⟩, ht'⟩ := TS.placed_member H hi hD hm
  have hl : m.label = l := by simpa using List.find?_some hm
  cases rowy_principal hT ht with
  | «name» h =>
    have hty : T = m.ty := by
      simp only [Program.memberTy, ← hd, hD, Option.bind_some, hm, Option.map_some,
        Option.some.injEq] at h
      exact h.symm
    subst hty
    exact ⟨_, hl ▸ OccT.member hD (List.mem_of_find?_eq_some hm), hF', ht'⟩

/-- A fallback of a type of a row. -/
theorem tyAt_fallback {P : Program} {Φ : Frame} {l : Nat} {f : Expr} {T : Ty} (hT : Rowy T)
    (h : TyAt P A ⟨Φ, .given l (some f)⟩ T) : TyAt P A ⟨Φ, f⟩ T := by
  obtain ⟨Γ, ho, hF, ht⟩ := h
  cases rowy_principal hT ht with
  | given _ hf => exact ⟨Γ, .fallback ho, hF, hf f rfl⟩

/-- The operator that binds the nearest binder, with the type of its list. -/
theorem OccT.nearest {P : Program} {d : Nat} {Γ : Scope} {oe : List Expr} {ow : Option Nat} {e : Expr}
    (h : OccT P d Γ oe ow e) {op : Expr} {oe' : List Expr} (hoe : oe = op :: oe') :
    ∃ (Γ' : Scope) (l b : Expr) (E : Elem), OccT P d Γ' oe' ow op ∧ op.bodyOp? = some (l, b) ∧
      Typed P Γ' l (.list E) ∧ Γ = Γ'.push (.elem E) := by
  induction h with
  | member => cases hoe
  | size => cases hoe
  | sizeOf => cases hoe
  | part _ _ _ _ ih => exact ih hoe
  | operand _ _ ih => exact ih hoe
  | body ho hb hT _ _ => cases hoe; exact ⟨_, _, _, _, ho, hb, hT, rfl⟩
  | fallback _ ih => exact ih hoe

/-- The operator that binds the binder `k`, with the type of its list. -/
theorem OccT.operatorAt {P : Program} : ∀ (k : Nat) {d : Nat} {Γ : Scope} {oe : List Expr}
    {ow : Option Nat} {e : Expr} (_ : OccT P d Γ oe ow e) {op : Expr}, oe[k]? = some op →
    ∃ (Γ' : Scope) (l b : Expr) (E : Elem), OccT P d Γ' (oe.drop (k + 1)) ow op ∧
      op.bodyOp? = some (l, b) ∧ Typed P Γ' l (.list E) ∧ Γ.binders[k]? = some (.elem E) ∧
      Γ' = ⟨Γ.definition, Γ.binders.drop (k + 1)⟩
  | 0, _, _, oe, _, _, h, op, hk => by
    cases oe with
    | nil => simp at hk
    | cons x tl =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      obtain ⟨Γ', l, b, E, h1, h2, h3, rfl⟩ := h.nearest rfl
      exact ⟨Γ', l, b, E, h1, h2, h3, by simp [Scope.push], by simp [Scope.push]⟩
  | k + 1, _, _, oe, _, _, h, op, hk => by
    cases oe with
    | nil => simp at hk
    | cons x tl =>
      simp only [List.getElem?_cons_succ] at hk
      obtain ⟨Γ', l, b, E, h1, h2, h3, rfl⟩ := h.nearest rfl
      obtain ⟨Γ'', l', b', E', g1, g2, g3, g4, g5⟩ := OccT.operatorAt k h1 hk
      exact ⟨Γ'', l', b', E', by simpa using g1, g2, g3, by simpa [Scope.push] using g4,
        by simpa [Scope.push] using g5⟩

/-- A binder of the type of a row is of an operator whose list is one of rows. -/
theorem tyAt_binder {P : Program} {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    {k : Nat} {t : Thunk} {j : Nat} {op : Expr} {T : Ty} (hT : Rowy T)
    (hk : bs[k]? = some ((t, j), op)) (h : TyAt P A ⟨.mk i bs ow, .binder k⟩ T) :
    ∃ dd l b, T = .elem (.row dd) ∧ op.bodyOp? = some (l, b) ∧
      TyAt P A ⟨outside i bs ow k, l⟩ (.list (.row dd)) := by
  obtain ⟨Γ, ho, hF, ht⟩ := h
  have hop : (Frame.mk i bs ow).operators[k]? = some op := by
    show (bs.map (·.2))[k]? = some op
    rw [List.getElem?_map, hk]
    rfl
  obtain ⟨Γ', l, b, E, h1, h2, h3, h4, rfl⟩ := ho.operatorAt k hop
  cases rowy_principal hT ht with
  | binder h =>
    rw [h4] at h
    cases h
    obtain ⟨dd, hE | hE⟩ := hT
    · cases hE
      refine ⟨dd, l, b, rfl, h2, _, ?_, frameW_drop hF (k + 1), h3⟩
      have hops : (outside i bs ow k).operators = (Frame.mk i bs ow).operators.drop (k + 1) := by
        simp [outside, Frame.operators, Frame.bound, List.map_drop]
      rw [hops]
      exact .operand h1 h2
    · cases hE

/-- An occurrence has evidence. -/
theorem OccT.toOcc {w : Ir.World} (H : TS.Hyp w A) {d : Nat} {Γ : Scope} {oe : List Expr}
    {ow : Option Nat} {e : Expr} (h : OccT w.ctx.prog d Γ oe ow e) :
    ∃ a, Occ w.ctx.prog A d Γ e a := by
  induction h with
  | member hD hm => exact ⟨_, .member hD hm⟩
  | size hD ht hr => exact ⟨_, .size hD ht hr⟩
  | sizeOf hD ht hr => exact ⟨_, .sizeOf hD ht hr⟩
  | part _ hp hn hg ih =>
    obtain ⟨a, ha⟩ := ih
    exact TS.occ_part H ha hn hg hp
  | operand _ hb ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨al, _, -, h⟩ := TS.occ_operand H ha hb
    exact ⟨al, h⟩
  | body _ hb hT hty ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨_, ab, hp, -⟩ := TS.occ_operand H ha hb
    exact ⟨ab, .body ha hb hp hT hty⟩
  | fallback _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact TS.occ_fallback H ha

/-- The body of a `map` whose elements are rows. -/
theorem tyAt_map {w : Ir.World} (H : TS.Hyp w A) {Φ : Frame} {l b : Expr} {dd : Nat} {v : Value}
    {ts : List Thunk} (h : TyAt w.ctx.prog A ⟨Φ, .map l b⟩ (.list (.row dd)))
    (ho : TS.OutOK w A ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) {j : Nat}
    (hj : j ≠ 0) : TyAt w.ctx.prog A ⟨Φ.extend (.map l b) t j, b⟩ (.elem (.row dd)) := by
  obtain ⟨Γ, hocc, hF, hty⟩ := h
  cases rowy_principal ⟨dd, Or.inr rfl⟩ hty with
  | map hl hb =>
    rename_i E
    obtain ⟨a, hoc⟩ := OccT.toOcc H hocc
    obtain ⟨al, ab, -, hal⟩ := TS.occ_operand H hoc (rfl : (Expr.map l b).bodyOp? = some (l, b))
    have htt := TS.operand_elems ho hv ⟨hal, hF⟩ hl t ht
    exact ⟨Γ.push (.elem E), OccT.body (P := w.ctx.prog) hocc rfl hl hb,
      TS.frameW_extend_pos hF htt (TS.elem_wf H ⟨hoc, hF⟩ hl) hj, hb⟩

/-! ## Values of rows -/

theorem rowT_forced {P : Program} {S : Place → Value → Prop} (hS : ∀ r x, S r x → RowOk P A r x)
    {t : Thunk} {v : Value} (ht : RowT P A t) (hf : Forced S t v) : ∀ i, v = .inst i → i.path ≠ rowPath := by
  rcases hf with rfl | ⟨e, Ψ, rfl, h⟩
  · exact ht
  · obtain ⟨dd, hT⟩ := ht
    exact (hS _ _ h).1 dd hT

/-- **What a value of the place `π` is, when its expression has the type of a row**, from what the
values of the reads are. -/
theorem Origin.row {w : Ir.World} (H : TS.Hyp w A) {S : Place → Value → Prop} {π : Place}
    (hcl : CleanF w.ctx.prog A π.frame) (he : ¬ π.IsElement)
    (hS : ∀ r x, S r x → RowOk w.ctx.prog A r x)
    (hl : ∀ l b u, π.expr = .map l b → S ⟨π.frame, l⟩ u → TS.OutOK w A ⟨π.frame, l⟩ (.val u))
    {v : Value} (h : Origin w.ctx.prog A S π v) : RowOk w.ctx.prog A π v := by
  have none : ∀ {x}, NoRow w.ctx.prog A π → RowOk w.ctx.prog A π x := fun hn =>
    ⟨fun dd hT => absurd hT (hn _ ⟨dd, Or.inl rfl⟩), fun dd hT => absurd hT (hn _ ⟨dd, Or.inr rfl⟩)⟩
  cases h with
  | rigid h =>
    refine ⟨fun dd _ i hi => ?_, fun dd _ ts hts => ?_⟩
    · subst hi; cases h with | scalar h => simp [view] at h
    · rw [h.asList_none] at hts; cases hts
  | read h hp =>
    exact ⟨fun dd hT => (hS _ _ h).1 dd (hp _ ⟨dd, Or.inl rfl⟩ hT),
      fun dd hT => (hS _ _ h).2 dd (hp _ ⟨dd, Or.inr rfl⟩ hT)⟩
  | self hn => exact none hn
  | apply _ hn => exact none hn
  | keyed hn => exact none hn
  | @binder k t v hx ht hf =>
    obtain ⟨⟨i, bs, ow⟩, x⟩ := π
    simp only at hx
    subst hx
    obtain ⟨j, op, hb, hpos⟩ := TS.binders_getElem ht
    have hj : j ≠ 0 := by
      rintro rfl
      exact he ⟨k, rfl, hpos⟩
    refine ⟨fun dd hT => ?_, fun dd hT => ?_⟩
    · obtain ⟨dd', l, b, hdd, hop, hTl⟩ := tyAt_binder ⟨dd, Or.inl rfl⟩ hb hT
      cases hdd
      cases hcl with
      | mk _ _ hr => exact rowT_forced hS (hr k t j op l b hb hj hop dd hTl) hf
    · obtain ⟨dd', l, b, hdd, -⟩ := tyAt_binder ⟨dd, Or.inr rfl⟩ hb hT
      cases hdd
  | elem h hv hm hf hp hn =>
    exact ⟨fun dd hT => rowT_forced hS ((hS _ _ h).2 dd (hp dd hT) _ hv _ hm) hf,
      fun dd hT => absurd hT (hn dd)⟩
  | @list es ty hx =>
    obtain ⟨Φ, x⟩ := π
    simp only at hx
    subst hx
    refine ⟨fun _ _ i hi => (by cases hi), fun dd hT ts hts t ht => ?_⟩
    cases hts
    obtain ⟨e, hm, rfl⟩ := List.mem_map.mp ht
    exact ⟨dd, tyAt_part ⟨dd, Or.inr rfl⟩ (by simpa [Expr.parts] using hm) rfl (by simp [Expr.IsGiven]) hT
      fun Γ h => by cases h with | list h _ => exact h e hm⟩
  | map hx h hv =>
    obtain ⟨Φ, x⟩ := π
    simp only at hx
    subst hx
    refine ⟨fun _ _ i hi => (by cases hi), fun dd hT ts hts t ht => ?_⟩
    cases hts
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht
    exact ⟨dd, tyAt_map H hT (hl _ _ _ rfl h) hv (List.getElem_mem hi) (Nat.succ_ne_zero i)⟩
  | sub h =>
    refine ⟨fun _ _ i hi => (by cases hi), fun dd hT ts hts t ht => ?_⟩
    cases hts
    obtain ⟨r, u, ts, h, hv, hm, hp⟩ := h t ht
    exact (hS _ _ h).2 dd (hp dd hT) ts hv t hm

/-! ## The rule of a place -/

/-- A value of a good place whose types are those of an element that holds no instance is rigid. -/
theorem rigid_of_types {w : Ir.World} (H : TS.Hyp w A) {π : Place} {v : Value}
    (hP : ∃ d Γ a, PlaceTyW w.ctx.prog A π d Γ a) (hty : TS.OutOK w A π (.val v)) (hs : ¬ π.expr.IsSizeOf)
    (h : ∀ Γ T, TypedP w.ctx.prog Γ π.expr T → ∃ E : Elem, T = .elem E ∧ E.instDefs = none) : v.Rigid := by
  by_contra hr
  obtain ⟨d, Γ, a, hP⟩ := hP
  obtain ⟨T, hT⟩ := infra.occTyped w.ctx A d Γ π.expr a H.setup hP.1 hs
  obtain ⟨T', hsub, hT'⟩ := Typed.principal hT
  obtain ⟨E, rfl, hE⟩ := h Γ T' hT'
  obtain ⟨E', rfl, hE'⟩ : ∃ E', T = .elem E' ∧ E'.instDefs = none := by
    cases hsub with
    | refl => exact ⟨E, rfl, hE⟩
    | elem h => cases h <;> first | exact ⟨_, rfl, hE⟩ | cases hE
  clear hE
  have hE := hE'
  have ht := hty v rfl hr d Γ a hP _ hT
  obtain ⟨_, _, _, S, hS, _⟩ := TS.valTyW_elem_inst ht hr
  rw [hE] at hS
  cases hS

theorem callee_not_row {T T' : Ty} (hT : Rowy T) (h : Ty.Sub T'.callee T) : False := by
  obtain ⟨dd, rfl | rfl⟩ := hT
  · cases T' with
    | elem E => cases E <;> simp only [Ty.callee] at h <;> cases h with
      | elem h => cases h
    | list E => cases E <;> simp only [Ty.callee] at h <;> cases h
    | keyed => simp only [Ty.callee] at h; cases h
  · cases T' with
    | elem E => cases E <;> simp only [Ty.callee] at h <;> cases h
    | list E => cases E <;> simp only [Ty.callee] at h <;> cases h with
      | list h => cases h
    | keyed => simp only [Ty.callee] at h; cases h with
      | keyedList h => cases h

/-- What a place of a frame is bound to is in no instance of a thunk of that instance. -/
theorem argument_frame {i : Instance} {l : Nat} {e : Expr} {Ψ : Frame}
    (h : i.argument l = some (.pending e Ψ)) : Ψ.instance ≠ i := by
  intro he
  have hm := RKP.argument_mem h
  obtain ⟨j, bs, ow⟩ := Ψ
  simp only [Frame.instance] at he
  subst he
  obtain ⟨d, p, args⟩ := j
  have h1 := List.sizeOf_lt_of_mem hm
  simp only [Frame.mk.sizeOf_spec, Instance.mk.sizeOf_spec, Prod.mk.sizeOf_spec,
    Thunk.pending.sizeOf_spec, Instance.arguments] at h1
  omega

/-- A member of the type of a row is bound by no argument. -/
theorem noRow_argument {w : Ir.World} {Φ : Frame} {l : Nat} {fb : Option Expr} {e : Expr} {Ψ : Frame}
    (hb : Φ.instance.argument l = some (.pending e Ψ)) : NoRow w.ctx.prog A ⟨Φ, .given l fb⟩ := by
  rintro T hT ⟨Γ, -, hF, ht⟩
  obtain ⟨-, hi, hd, -⟩ := TS.frameW_inv hF
  have hne := argument_frame hb
  have hm := RKP.argument_mem hb
  cases rowy_principal hT ht with
  | given hty _ =>
    rw [← hd] at hty
    generalize Φ.instance = i at hne hi hty hm
    cases hi with
    | @mk d p args hb' hs =>
      obtain ⟨D, m, hD, hmm, -⟩ := hb' _ hm
      have ht' := hs _ hm D m hD hmm
      have hT' : T = m.ty := by
        simp only [Instance.definition, Program.memberTy, hD, Option.bind_some, hmm, Option.map_some,
          Option.some.injEq] at hty
        exact hty.symm
      subst hT'
      cases ht' with
      | pending _ _ _ htr => exact hne (htr.2 hT)

/-- The values that `unique` and `index` read. -/
theorem keys_mem {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c M ts rs os) : ∀ o ∈ os, (∃ r ∈ rs, M r = some o) ∨
      ∃ v, o = .val v ∧ Thunk.ready v ∈ ts := by
  have force : ∀ {t : Thunk} {rt : List Place} {o : Outcome} {rest : List Thunk} {rr : List Place},
      Forces M t rt o → (∃ r ∈ rt ++ rr, M r = some o) ∨ ∃ v, o = .val v ∧ Thunk.ready v ∈ t :: rest := by
    intro t rt o rest rr h
    cases h with
    | ready => exact Or.inr ⟨_, rfl, List.mem_cons_self⟩
    | pending h => exact Or.inl ⟨_, by simp, h⟩
  have up : ∀ {t : Thunk} {o : Outcome} {rest : List Thunk} {qs rr : List Place},
      ((∃ r ∈ rr, M r = some o) ∨ ∃ v, o = .val v ∧ Thunk.ready v ∈ rest) →
      (∃ r ∈ qs ++ rr, M r = some o) ∨ ∃ v, o = .val v ∧ Thunk.ready v ∈ t :: rest := by
    rintro t o rest qs rr (⟨r, hr, h⟩ | ⟨v, hv, h⟩)
    · exact Or.inl ⟨r, List.mem_append_right _ hr, h⟩
    · exact Or.inr ⟨v, hv, List.mem_cons_of_mem _ h⟩
  induction h with
  | nil => simp
  | @cons t rest j ps rt rr oks os hf hp hk _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · rw [List.append_assoc]
      exact force hf
    · rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨p, hp, hM⟩ := Lemma.Ir.Gets.mem_out hk o ho
        exact Or.inl ⟨p, by simp [hp], hM⟩
      · exact up (ih o ho)
  | none hf _ _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact force hf
    · exact up (ih o ho)

/-- What `find` gives is what forcing an element of its list gives. -/
theorem finds_forced {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame} {cond : Expr} {v : Value} {o : Outcome}
    {k : Nat} {ts : List Thunk} {rs : List Place} (h : Finds c M op Φ cond k ts rs o) :
    o = .val v → ∃ t ∈ ts, ∃ rt, Forces M t rt (.val v) ∧ ∀ r ∈ rt, r ∈ rs := by
  induction h with
  | nil => intro h; simp [Ctx.raise] at h
  | isTrue _ hf =>
    rintro rfl
    exact ⟨_, List.mem_cons_self, _, hf, fun r hr => List.mem_cons_of_mem _ hr⟩
  | isFalse _ _ ih =>
    intro h
    obtain ⟨t, ht, rt, hf, hs⟩ := ih h
    exact ⟨t, List.mem_cons_of_mem _ ht, rt, hf, fun r hr => List.mem_cons_of_mem _ (hs r hr)⟩
  | other _ hn => rintro rfl; exact absurd rfl (hn v)

/-- What `index` gives: the rows that it read. -/
theorem keyedOut_index {c : Ctx} {Φ : Frame} {vs : List Value} {v : Value}
    (h : keyedOut c Φ true vs = some (.val v)) :
    ∃ rows, c.prog.parseRows vs.length vs = some rows ∧ v = .keyed rows := by
  unfold keyedOut at h
  obtain ⟨rows, hp, hr⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨rows, hp, ?_⟩
  split at hr
  · exact absurd rfl (Lemma.Ir.RankFamE.violationOf_noValue hr v)
  · split at hr
    · simpa using hr.symm
    · rename_i h1 h2
      exact absurd (Or.inr ⟨rfl, h2⟩) h1

theorem forced_of {M : Memo} {rs rt : List Place} {t : Thunk} {v : Value} (h : Forces M t rt (.val v))
    (hs : ∀ r ∈ rt, r ∈ rs) : Forced (fun r x => r ∈ rs ∧ M r = some (.val x)) t v := by
  cases h with
  | ready => exact Or.inl rfl
  | pending h => exact Or.inr ⟨_, _, rfl, hs _ (by simp), h⟩

/-- **Where a value that the rule of a good place gives comes from**: from the values that it read. -/
theorem step_origin {w : Ir.World} (H : TS.Hyp w A) {M : Memo} {π : Place} {rs : List Place}
    {v : Value}
    (hreq : ∀ l fb, π.expr = .given l fb →
      π.frame.instance.argument l = none → w.ctx.req (π.frame.keyOf l) = none)
    (hg : Ir.GoodP w A π) (h : Step w.ctx M π rs (.val v))
    (hty : TS.OutOK w A π (.val v)) (hro : ∀ r ∈ rs, ∀ o, M r = some o → TS.OutOK w A r o) :
    Origin w.ctx.prog A (fun r x => r ∈ rs ∧ M r = some (.val x)) π v := by
  by_cases hr : v.Rigid
  · exact .rigid hr
  have hP : ∃ d Γ a, PlaceTyW w.ctx.prog A π d Γ a := by
    obtain ⟨⟨r, l, d, Γ, ops, a, -, hocc, hfr, -⟩, -⟩ := hg
    exact ⟨d, Γ, a, hocc.toOcc, hfr⟩
  have rig : ¬ π.expr.IsSizeOf → (∀ Γ T, TypedP w.ctx.prog Γ π.expr T →
      ∃ E : Elem, T = .elem E ∧ E.instDefs = none) → Origin w.ctx.prog A
        (fun r x => r ∈ rs ∧ M r = some (.val x)) π v :=
    fun hs h => absurd (rigid_of_types H hP hty hs h) hr
  have bodyPass : ∀ {Φ : Frame} {e l b : Expr} {T T' : Ty}, π = ⟨Φ, e⟩ → e.bodyOp? = some (l, b) →
      Rowy T → TyAt w.ctx.prog A π T → (∀ Γ, TypedP w.ctx.prog Γ e T → Typed w.ctx.prog Γ l T') →
      TyAt w.ctx.prog A ⟨Φ, l⟩ T' := by
    rintro Φ e l b T T' rfl hb hT h ht
    exact tyAt_operand hT hb h ht
  generalize result : Outcome.val v = out at h
  cases h with
  | boolean => cases result; exact absurd (Decide.rigid_bool _) hr
  | number => cases result; exact .rigid (.scalar (by simp [view]))
  | text => cases result; exact .rigid (.scalar (by simp [view]))
  | self =>
    cases result
    refine .self (noRow_of fun Γ T hT h => ?_)
    obtain ⟨dd, rfl | rfl⟩ := hT <;> cases h
  | «name» hD hm h =>
    cases result
    exact .read ⟨List.mem_singleton_self _, h⟩ fun T hT ht => tyAt_member H hD hm hT ht
  | binder ht hf => cases result; exact .binder rfl ht (forced_of hf fun _ h => h)
  | @project Φ e l ds ty j D m _ he hD hm h =>
    cases result
    refine .read ⟨by simp, h⟩ fun T hT ht => ?_
    obtain ⟨Γ, ho, hF, ht⟩ := ht
    cases rowy_principal hT ht with
    | project hte hmm _ =>
      obtain ⟨a, hoc⟩ := ho.toOcc (A := A) H
      obtain ⟨pa, hpa⟩ := TS.occ_part H hoc rfl (by simp [Expr.IsGiven])
        (show e ∈ (Expr.project e l ds _).parts by simp [Expr.parts])
      have hv := hro _ (by simp) _ he _ rfl (fun h => by cases h with | scalar h => simp [view] at h)
        _ _ _ ⟨hpa, hF⟩ _ hte
      obtain ⟨j', hj, -, S, hS, hd⟩ := TS.valTyW_elem_inst hv
        (fun h => by cases h with | scalar h => simp [view] at h)
      cases hj
      simp only [Elem.instDefs, Option.some.injEq] at hS
      subst hS
      obtain ⟨T', -, hs⟩ := hmm _ hd
      exact (callee_not_row hT hs).elim
  | projectNone _ hn => cases result; exact absurd rfl (hn v)
  | apply =>
    cases result
    refine .apply rfl (noRow_of fun Γ T hT h => ?_)
    obtain ⟨dd, rfl | rfl⟩ := hT <;> cases h
  | givenBound hb h =>
    cases result
    obtain ⟨e, Ψ, rfl, -, -⟩ := RKP.goodI_arg (Lemma.Ir.QueryDepthW.Rank.RKR.goodF_inst hg.inv.2) hb
    cases h with
    | pending h =>
      exact .read ⟨List.mem_singleton_self _, h⟩ fun T hT ht => absurd ht (noRow_argument hb T hT)
  | givenSupplied hb _ _ hr' => cases result; exact absurd ((hreq _ _ rfl hb).symm.trans hr') (by simp)
  | givenFallback _ _ h =>
    cases result
    exact .read ⟨List.mem_singleton_self _, h⟩ fun T hT ht => tyAt_fallback hT ht
  | unit => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | sizeOf _ _ _ h ho =>
    cases result
    rcases sizeOut_cases ho with he | ⟨r, he⟩
    · exact .read ⟨List.mem_singleton_self _, he ▸ h⟩ fun T _ ⟨_, _, _, ht⟩ =>
        absurd ht.not_sizeOf (by simp [Expr.IsSizeOf])
    · simp [Ctx.raise] at he
  | prim _ ho =>
    cases result
    obtain ⟨vs, -, h⟩ := (Lemma.Ir.FSeek.strict_cases ho).resolve_left (by rintro ⟨_, _, h⟩; cases h)
    exact .rigid (TS.GivenP.primOut_rigid h)
  | range => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | lower => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by
                cases h
                exact ⟨_, rfl, Lemma.Ir.QueryDepthW.TS.GivenP.rangeOf_instDefs _⟩
  | upper => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by
                cases h
                exact ⟨_, rfl, Lemma.Ir.QueryDepthW.TS.GivenP.rangeOf_instDefs _⟩
  | isVeto => exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | member => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | and => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | or => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | @choose Φ d bs ty _ _ h =>
    cases result
    rcases TS.chooses_out h with hn | ⟨x, hx, hM, hin⟩
    · exact absurd rfl (hn v)
    · refine .read ⟨hx, hM⟩ fun T hT ht => ?_
      refine tyAt_part hT ?_ rfl (by simp [Expr.IsGiven]) ht fun Γ h => ?_
      · simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
        rcases hin with rfl | ⟨c, hc⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨_, List.mem_reverse.mp hc, by simp⟩
      · cases h with
        | choose hd _ hb _ =>
          rcases hin with rfl | ⟨c, hc⟩
          · exact hd
          · exact hb _ (List.mem_reverse.mp hc)
  | violate _ ho =>
    cases result
    obtain ⟨vs, -, h⟩ := (Lemma.Ir.FSeek.strict_cases ho).resolve_left (by rintro ⟨_, _, h⟩; cases h)
    simp [Ctx.raise] at h
  | list => cases result; exact .list rfl
  | @append Φ a b os _ hg' ho =>
    cases result
    obtain ⟨vs, hvs, h⟩ := (Lemma.Ir.FSeek.strict_cases ho).resolve_left (by rintro ⟨_, _, h⟩; cases h)
    obtain ⟨us, rfl⟩ : ∃ us, v = .list us := by
      unfold appendOut at h
      split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        exact ⟨_, rfl⟩
      · cases h
    obtain ⟨x, y, rfl, xs, ys, hx, hy, hm⟩ := appendOut_mem h rfl
    obtain ⟨ox, oy, rfl, hMx, hMy⟩ := QueryDepthW.Family.gets_pair hg'
    obtain ⟨_, _, hox, hoy, hv⟩ := Lemma.Ir.mapM_value_two hvs
    cases hv
    refine .sub fun t ht => ?_
    rcases hm t ht with h | h
    · refine ⟨⟨Φ, a⟩, x, xs, ⟨by simp, by rw [hMx, hox]⟩, hx, h, fun dd hT => ?_⟩
      exact tyAt_part ⟨dd, Or.inr rfl⟩ (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) hT
        fun Γ h => by cases h with | append h _ _ => exact h
    · refine ⟨⟨Φ, b⟩, y, ys, ⟨by simp, by rw [hMy, hoy]⟩, hy, h, fun dd hT => ?_⟩
      exact tyAt_part ⟨dd, Or.inr rfl⟩ (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) hT
        fun Γ h => by cases h with | append _ h _ => exact h
  | map hl hv => cases result; exact .map rfl ⟨List.mem_singleton_self _, hl⟩ hv
  | mapNone _ hn => cases result; exact absurd rfl (hn v)
  | filter hl hv _ ho =>
    cases result
    obtain ⟨vs, -, h⟩ := (Lemma.Ir.FSeek.strict_cases ho).resolve_left (by rintro ⟨_, _, h⟩; cases h)
    cases h
    exact .sub fun t ht => ⟨_, _, _, ⟨List.mem_cons_self, hl⟩, hv, FIter.keep_mem ht, fun dd hT =>
      tyAt_operand ⟨dd, Or.inr rfl⟩ rfl hT fun Γ h => by cases h with | filter h _ => exact h⟩
  | filterNone _ hn => cases result; exact absurd rfl (hn v)
  | sort hl hv _ ho =>
    cases result
    obtain ⟨vs, -, h⟩ := (Lemma.Ir.FSeek.strict_cases ho).resolve_left (by rintro ⟨_, _, h⟩; cases h)
    cases h
    exact .sub fun t ht => ⟨_, _, _, ⟨List.mem_cons_self, hl⟩, hv, FIter.sortThunks_mem ht, fun dd hT =>
      tyAt_operand ⟨dd, Or.inr rfl⟩ rfl hT fun Γ h => by cases h with | sort h _ _ => exact h⟩
  | sortNone _ hn => cases result; exact absurd rfl (hn v)
  | find hl hv h =>
    cases result
    obtain ⟨t, ht, rt, hf, hs⟩ := finds_forced h rfl
    exact .elem ⟨List.mem_cons_self, hl⟩ hv ht (forced_of hf fun r hr => List.mem_cons_of_mem _ (hs r hr))
      (fun dd hT => tyAt_operand ⟨dd, Or.inl rfl⟩ rfl hT fun Γ h => by cases h with | find h _ => exact h)
      fun dd ⟨Γ, _, _, hT⟩ => by cases rowy_principal ⟨dd, Or.inr rfl⟩ hT
  | findNone _ hn => cases result; exact absurd rfl (hn v)
  | any => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | anyNone _ hn => cases result; exact absurd rfl (hn v)
  | all => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | allNone _ hn => cases result; exact absurd rfl (hn v)
  | sum =>
    cases result
    refine rig (by simp [Expr.IsSizeOf]) fun Γ T h => ?_
    cases h with
    | sum _ _ hT _ => rcases hT with rfl | ⟨m, rfl⟩ <;> exact ⟨_, rfl, rfl⟩
  | sumNone _ hn => cases result; exact absurd rfl (hn v)
  | product =>
    cases result
    refine rig (by simp [Expr.IsSizeOf]) fun Γ T h => ?_
    cases h with
    | product _ _ hT => rcases hT with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  | productNone _ hn => cases result; exact absurd rfl (hn v)
  | @top Φ l n os _ hg' ho =>
    cases result
    obtain ⟨vs, hvs, h⟩ := (Lemma.Ir.FSeek.strict_cases ho).resolve_left (by rintro ⟨_, _, h⟩; cases h)
    obtain ⟨us, rfl⟩ : ∃ us, v = .list us := by
      unfold topOut at h
      split at h
      · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
        split at h
        · cases h; exact ⟨_, rfl⟩
        · simp [Ctx.raise] at h
      · cases h
    obtain ⟨a, q, rfl, ts, hts, hm⟩ := topOut_mem h rfl
    obtain ⟨oa, on, rfl, hMa, hMn⟩ := QueryDepthW.Family.gets_pair hg'
    obtain ⟨_, _, hoa, hon, hv⟩ := Lemma.Ir.mapM_value_two hvs
    cases hv
    exact .sub fun t ht => ⟨⟨Φ, l⟩, a, ts, ⟨by simp, by rw [hMa, hoa]⟩, hts, hm t ht, fun dd hT =>
      tyAt_part ⟨dd, Or.inr rfl⟩ (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) hT
        fun Γ h => by cases h with | top h _ => exact h⟩
  | first hl hv h =>
    cases result
    exact .elem ⟨List.mem_cons_self, hl⟩ hv List.mem_cons_self
      (forced_of h fun r hr => List.mem_cons_of_mem _ hr)
      (fun dd hT => tyAt_part ⟨dd, Or.inl rfl⟩ (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) hT
        fun Γ h => by cases h with | first h => exact h)
      fun dd ⟨Γ, _, _, hT⟩ => by cases rowy_principal ⟨dd, Or.inr rfl⟩ hT
  | firstNone _ hn => cases result; exact absurd rfl (hn v)
  | last hl hv ht h =>
    cases result
    exact .elem ⟨List.mem_cons_self, hl⟩ hv (List.mem_of_getLast? ht)
      (forced_of h fun r hr => List.mem_cons_of_mem _ hr)
      (fun dd hT => tyAt_part ⟨dd, Or.inl rfl⟩ (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) hT
        fun Γ h => by cases h with | last h => exact h)
      fun dd ⟨Γ, _, _, hT⟩ => by cases rowy_principal ⟨dd, Or.inr rfl⟩ hT
  | lastNone _ hn => cases result; exact absurd rfl (hn v)
  | unique => cases result; exact rig (by simp [Expr.IsSizeOf]) fun Γ T h => by cases h; exact ⟨_, rfl, rfl⟩
  | uniqueNone _ hn => cases result; exact absurd rfl (hn v)
  | @index Φ l ts rk os _ u hl hv hK ho =>
    cases result
    obtain ⟨vs, hvs, h⟩ := (Lemma.Ir.FSeek.strict_cases ho).resolve_left (by rintro ⟨_, _, h⟩; cases h)
    obtain ⟨rows, hrows, hcase⟩ := keyedOut_index h
    subst hcase
    have elt : ∀ x ∈ vs, Elt (fun r x => r ∈ (⟨Φ, l⟩ : Place) :: rk ∧ M r = some (.val x)) x := by
      intro x hx
      rcases keys_mem hK _ (Lemma.Ir.BoundProof.mapM_value_mem hvs x hx) with ⟨r, hr, hM⟩ | ⟨y, hy, hm⟩
      · exact Or.inl ⟨r, List.mem_cons_of_mem _ hr, hM⟩
      · cases hy
        exact Or.inr ⟨_, _, _, ⟨List.mem_cons_self, hl⟩, hv, hm⟩
    have hm := Lemma.Ir.RankFamE.parseRows_mem _ _ _ _ hrows
    exact .keyed (noRow_of fun Γ T hT h => by obtain ⟨dd, rfl | rfl⟩ := hT <;> cases h)
      (fun r hr => elt _ (hm r hr).1) fun r hr x hx => elt _ ((hm r hr).2 x hx)
  | indexNone _ hn => cases result; exact absurd rfl (hn v)
  | @lookup Φ t ks os _ hg' ho =>
    cases result
    obtain ⟨vs, hvs, h⟩ := (Lemma.Ir.FSeek.strict_cases ho).resolve_left (by rintro ⟨_, _, h⟩; cases h)
    have hno : NoRow w.ctx.prog A ⟨Φ, .lookup t ks⟩ :=
      noRow_of fun Γ T hT h => by obtain ⟨dd, rfl | rfl⟩ := hT <;> cases h
    cases hg' with
    | cons hM _ =>
      unfold lookupOut at h
      split at h
      · rename_i rows vs'
        obtain ⟨ks, -, h⟩ := Option.map_eq_some_iff.mp h
        split at h
        · rename_i hex
          cases h
          obtain ⟨key, hk, -⟩ := hex.choose_spec
          exact .elem ⟨List.mem_cons_self, hM.trans (by rw [mapM_value_head hvs _ rfl])⟩ rfl
            (List.mem_map.mpr ⟨_, hk, rfl⟩) (Or.inl rfl) (fun dd hT => absurd hT (hno _ ⟨dd, Or.inl rfl⟩))
            fun dd hT => hno _ ⟨dd, Or.inr rfl⟩ hT
        · simp [Ctx.raise] at h
      · cases h
  | _ => cases result

end Late

end Lemma.Ir
