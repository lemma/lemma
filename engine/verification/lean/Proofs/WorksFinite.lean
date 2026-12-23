module
public import Proofs.WorksStart
public import Proofs.TypeSound.F_Apply
public import Proofs.RankKey

/-! There are finitely many places that a query may make (`MadeP`).

The frames of one instance have no more binders than its program nests list operators, and a binder is
bound to an element of a list that may not change, which has one value. An application makes an instance
of a definition with a smaller number (`Program.dnum`), and every row consumes a supplied list key. -/

@[expose] public section

open Classical

namespace Lemma.Ir.Works

variable {w : World} {A : Annotations} {S : Start}

/-! ## The expressions of a program -/

theorem subs_finite : ∀ (n : Nat) (e : Expr), sizeOf e ≤ n → {x : Expr | x.Sub e}.Finite
  | 0, e, h => by
    exfalso
    cases e <;> simp at h
  | n + 1, e, h => by
    have hp : (⋃ p ∈ {p | p ∈ e.parts}, {x : Expr | x.Sub p}).Finite :=
      (List.finite_toSet e.parts).biUnion fun p hp => subs_finite n p (by
        have := Expr.sizeOf_lt_of_mem_parts hp
        omega)
    refine ((Set.finite_singleton e).union hp).subset fun x hx => ?_
    rcases Relation.ReflTransGen.cases_tail hx with rfl | ⟨y, hy, hm⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_biUnion (show y ∈ {p | p ∈ e.parts} from hm) hy)

/-- The expressions that a place of a program may be at, and a bound of their size. -/
theorem exprs_finite (P : Program) : {e : Expr | P.HasExpr e}.Finite := by
  have h : (⋃ D ∈ {D | D ∈ P.definitions},
      ((⋃ m ∈ {m | m ∈ D.members}, {x : Expr | x.Sub m.expr}) ∪
        ⋃ t ∈ {t | t ∈ D.tables}, ⋃ r ∈ {r | r ∈ t.rows},
          ({x : Expr | x.Sub r.size} ∪ {.sizeOf t.measure r.name}))).Finite :=
    (List.finite_toSet P.definitions).biUnion fun D _ =>
      ((List.finite_toSet D.members).biUnion fun m _ => subs_finite _ m.expr le_rfl).union
        ((List.finite_toSet D.tables).biUnion fun t _ =>
          (List.finite_toSet t.rows).biUnion fun r _ =>
            (subs_finite _ r.size le_rfl).union (Set.finite_singleton _))
  refine h.subset ?_
  rintro e ⟨D, hD, ⟨m, hm, hs⟩ | ⟨t, ht, r, hr, hs⟩⟩
  · exact Set.mem_biUnion (show D ∈ {D | D ∈ P.definitions} from hD)
      (Or.inl (Set.mem_biUnion (show m ∈ {m | m ∈ D.members} from hm) hs))
  · refine Set.mem_biUnion (show D ∈ {D | D ∈ P.definitions} from hD) (Or.inr ?_)
    refine Set.mem_biUnion (show t ∈ {t | t ∈ D.tables} from ht) ?_
    exact Set.mem_biUnion (show r ∈ {r | r ∈ t.rows} from hr) hs

/-- The expression of an occurrence is one of the program, also the size of a unit. -/
theorem occR_hasExpr {P : Program} {d : Nat} {Γ : Scope} {ops : List (Nat × Nat)} {oe : List Expr}
    {ow : Option Nat} {e : Expr} {a : Ann} (h : OccR P A d Γ ops oe ow e a) : P.HasExpr e := by
  induction h with
  | member hD hm =>
    exact ⟨_, List.mem_of_getElem? hD, Or.inl ⟨_, hm, Relation.ReflTransGen.refl⟩⟩
  | size hD ht hr =>
    exact ⟨_, List.mem_of_getElem? hD, Or.inr ⟨_, ht, _, hr, Or.inl Relation.ReflTransGen.refl⟩⟩
  | sizeOf hD ht hr => exact ⟨_, List.mem_of_getElem? hD, Or.inr ⟨_, ht, _, hr, Or.inr rfl⟩⟩
  | part ho hp hn hg ih => exact Lemma.Ir.hasExpr_part ih (List.of_mem_zip hp).1
  | operand ho hb hp ih => exact Lemma.Ir.hasExpr_part ih (by rw [Expr.parts_of_bodyOp hb]; simp)
  | body ho hb hp hT hty hrb ih => exact Lemma.Ir.hasExpr_part ih (by rw [Expr.parts_of_bodyOp hb]; simp)
  | fallback ho hp ih => exact Lemma.Ir.hasExpr_part ih (List.of_mem_zip hp).1

/-- An expression inside list operators is smaller by as many as there are of them. -/
theorem occR_size {P : Program} {N : Nat} (hN : ∀ e, P.HasExpr e → sizeOf e ≤ N) {d : Nat}
    {Γ : Scope} {ops : List (Nat × Nat)} {oe : List Expr}
    {ow : Option Nat} {e : Expr} {a : Ann} (h : OccR P A d Γ ops oe ow e a) :
    sizeOf e + oe.length ≤ N := by
  have hh := occR_hasExpr h
  induction h with
  | member hD hm => simpa using hN _ hh
  | size hD ht hr => simpa using hN _ hh
  | sizeOf hD ht hr => simpa using hN _ hh
  | part ho hp hn hg ih =>
    have h1 := ih (occR_hasExpr ho)
    have h2 := Expr.sizeOf_lt_of_mem_parts (List.of_mem_zip hp).1
    omega
  | @operand _ _ _ _ _ l b _ _ _ ho hb hp ih =>
    have h1 := ih (occR_hasExpr ho)
    have h2 := Expr.sizeOf_lt_of_mem_parts (p := l) (by rw [Expr.parts_of_bodyOp hb]; simp)
    omega
  | @body _ _ _ _ _ l b _ _ _ _ ho hb hp hT _ hty hrb ih =>
    have h1 := ih (occR_hasExpr ho)
    have h2 := Expr.sizeOf_lt_of_mem_parts (p := b) (by rw [Expr.parts_of_bodyOp hb]; simp)
    simp only [List.length_cons]
    omega
  | @fallback _ _ _ _ l fb _ _ f ho hp ih =>
    have h1 := ih (occR_hasExpr ho)
    have h2 := Expr.sizeOf_lt_of_mem_parts (p := f) (e := .given l fb) (List.of_mem_zip hp).1
    omega

theorem good_occR {π : Place} (h : GoodP w A π) : ∃ Γ ops a,
    OccR w.ctx.prog A π.frame.instance.definition Γ ops π.frame.operators π.frame.owner π.expr a := by
  cases h with
  | mk ht hf =>
    obtain ⟨_, _, d, Γ, ops, a, rfl, ho, -⟩ := ht
    exact ⟨Γ, ops, a, ho⟩

theorem good_hasExpr {π : Place} (h : GoodP w A π) : w.ctx.prog.HasExpr π.expr :=
  let ⟨_, _, _, ho⟩ := good_occR h
  occR_hasExpr ho

/-! ## The frames of an instance -/

/-- A list that may not change has finitely many values: its place has one outcome. -/
def ListsFinite (w : World) (A : Annotations) (S : Start) : Prop :=
  ∀ {Φ : Frame} {op l b : Expr}, MadeP w A S ⟨Φ, op⟩ → op.bodyOp? = some (l, b) →
    ¬ w.Changes ⟨Φ, l⟩ → {v | MayOut w ⟨Φ, l⟩ (.val v)}.Finite

/-- The made frames with one binder more than the frame `Φ`. -/
theorem extends_finite (hL : ListsFinite w A S) (Φ : Frame) (hf : MadeF w A S Φ) :
    {Ψ | ∃ op t j, GoodP w A ⟨Φ, op⟩ ∧ Ψ = Φ.extend op t j ∧ ∃ l b, op.bodyOp? = some (l, b) ∧
      ((t = .pending l Φ ∧ j = 0) ∨ ∃ v ts k, ¬ w.Changes ⟨Φ, l⟩ ∧ MayOut w ⟨Φ, l⟩ (.val v) ∧
        v.asList? = some ts ∧ ts[k]? = some t ∧ j = k + 1)}.Finite := by
  have hE : {op | GoodP w A ⟨Φ, op⟩}.Finite :=
    (exprs_finite w.ctx.prog).subset fun op h => good_hasExpr h
  refine (hE.biUnion (t := fun op => {Ψ | ∃ t j, Ψ = Φ.extend op t j ∧
    ∃ l b, op.bodyOp? = some (l, b) ∧
      ((t = .pending l Φ ∧ j = 0) ∨ ∃ v ts k, ¬ w.Changes ⟨Φ, l⟩ ∧ MayOut w ⟨Φ, l⟩ (.val v) ∧
        v.asList? = some ts ∧ ts[k]? = some t ∧ j = k + 1)}) ?_).subset ?_
  · intro op hg
    cases hb : op.bodyOp? with
    | none => simp
    | some lb =>
      obtain ⟨l, b⟩ := lb
      by_cases hc : w.Changes ⟨Φ, l⟩
      · refine (Set.finite_singleton (Φ.extend op (.pending l Φ) 0)).subset ?_
        rintro Ψ ⟨t, j, rfl, l', b', he, ⟨rfl, rfl⟩ | ⟨v, ts, k, hn, -⟩⟩
        · cases he; rfl
        · cases he; exact absurd hc hn
      · have hV := (hL ⟨hg, hf⟩ hb hc).biUnion (t := fun v =>
          {Ψ | Ψ ∈ (v.asList?.getD []).zipIdx.map fun x => Φ.extend op x.1 (x.2 + 1)})
          fun v _ => List.finite_toSet _
        refine ((Set.finite_singleton (Φ.extend op (.pending l Φ) 0)).union hV).subset ?_
        rintro Ψ ⟨t, j, rfl, l', b', he, ⟨rfl, rfl⟩ | ⟨v, ts, k, hn, hv, hl, hk, rfl⟩⟩
        · cases he; exact Or.inl rfl
        · cases he
          refine Or.inr (Set.mem_biUnion (show v ∈ {v | MayOut w ⟨Φ, l⟩ (.val v)} from hv) ?_)
          change Φ.extend op t (k + 1) ∈ (v.asList?.getD []).zipIdx.map _
          rw [hl]
          exact List.mem_map.mpr
            ⟨(t, k), List.mem_of_getElem? (i := k) (by simp [List.getElem?_zipIdx, hk]), rfl⟩
  · rintro Ψ ⟨op, t, j, hg, rfl, h⟩
    exact Set.mem_biUnion (show op ∈ {op | GoodP w A ⟨Φ, op⟩} from hg) ⟨t, j, rfl, h⟩

/-- The owners of the frames of a program: none, or a member of a definition. -/
def Owners (P : Program) : Set (Option Nat) :=
  {none} ∪ ⋃ D ∈ {D | D ∈ P.definitions}, (fun m : MemberDecl => some m.label) '' {m | m ∈ D.members}

theorem owners_finite (P : Program) : (Owners P).Finite :=
  (Set.finite_singleton _).union ((List.finite_toSet _).biUnion fun _ _ => (List.finite_toSet _).image _)

/-- The owner of an occurrence is a member of a definition, or none. -/
theorem occR_owner {P : Program} {d : Nat} {Γ : Scope} {ops : List (Nat × Nat)} {oe : List Expr}
    {ow : Option Nat} {e : Expr} {a : Ann} (h : OccR P A d Γ ops oe ow e a) : ow ∈ Owners P := by
  induction h with
  | @member D m hD hm =>
    exact Or.inr (Set.mem_biUnion (show D ∈ {D | D ∈ P.definitions} from List.mem_of_getElem? hD)
      ⟨m, hm, rfl⟩)
  | size => exact Or.inl rfl
  | sizeOf => exact Or.inl rfl
  | part _ _ _ _ ih => exact ih
  | operand _ _ _ ih => exact ih
  | body _ _ _ _ _ _ ih => exact ih
  | fallback _ _ ih => exact ih

theorem good_owner {π : Place} (h : GoodP w A π) : π.frame.owner ∈ Owners w.ctx.prog :=
  let ⟨_, _, _, ho⟩ := good_occR h
  occR_owner ho

/-- The start has finitely many instances, and finitely many frames of an owner of the program. -/
structure StartFinite (w : World) (S : Start) : Prop where
  inst : {i | S.inst i}.Finite
  frame : {Φ | S.frame Φ ∧ Φ.owner ∈ Owners w.ctx.prog}.Finite
  closed : ∀ {Φ}, S.frame Φ → S.inst Φ.instance

/-- The made frames of finitely many instances with `n` binders are finitely many, and those of the
start. -/
theorem frames_at (hL : ListsFinite w A S) (hS : StartFinite w S) {I : Set Instance} (hI : I.Finite) :
    ∀ n : Nat, {Φ | MadeF w A S Φ ∧ Φ.instance ∈ I ∧ Φ.bound.length = n ∧
      Φ.owner ∈ Owners w.ctx.prog}.Finite
  | 0 => by
    refine (((hI.prod (owners_finite w.ctx.prog)).image fun x => x.1.frameOf x.2).union
      hS.frame).subset ?_
    rintro Φ ⟨hf, hi, hn, ho⟩
    cases hf with
    | start h => exact Or.inr ⟨h, ho⟩
    | base h ow => exact Or.inl ⟨(_, ow), ⟨hi, ho⟩, rfl⟩
    | unknown => simp [Frame.extend, Frame.bound] at hn
    | element => simp [Frame.extend, Frame.bound] at hn
  | n + 1 => by
    refine (((frames_at hL hS hI n).biUnion fun Φ h => extends_finite hL Φ h.1).union hS.frame).subset ?_
    rintro Ψ ⟨hf, hi, hn, ho⟩
    cases hf with
    | start h => exact Or.inr ⟨h, ho⟩
    | base h => simp [Instance.frameOf, Frame.bound] at hn
    | @unknown Φ op l b hf hg hb =>
      refine Or.inl (Set.mem_biUnion (show Φ ∈ {Φ | _} from ⟨hf, hi, ?_, ho⟩)
        ⟨op, _, _, hg, rfl, l, b, hb, Or.inl ⟨rfl, rfl⟩⟩)
      simpa [Frame.extend, Frame.bound] using hn
    | @element Φ op l b v ts k t hf hg hb hc hv hl hk =>
      refine Or.inl (Set.mem_biUnion (show Φ ∈ {Φ | _} from ⟨hf, hi, ?_, ho⟩)
        ⟨op, _, _, hg, rfl, l, b, hb, Or.inr ⟨v, ts, k, hc, hv, hl, hk, rfl⟩⟩)
      simpa [Frame.extend, Frame.bound] using hn

/-- The made frames of finitely many instances are finitely many. -/
theorem frames_finite (hL : ListsFinite w A S) (hS : StartFinite w S) {I : Set Instance}
    (hI : I.Finite) :
    {Φ | MadeF w A S Φ ∧ Φ.instance ∈ I ∧ Φ.owner ∈ Owners w.ctx.prog}.Finite := by
  obtain ⟨N, hN⟩ := ((exprs_finite w.ctx.prog).image (fun e : Expr => sizeOf e)).bddAbove
  have hN' : ∀ e, w.ctx.prog.HasExpr e → sizeOf e ≤ N := fun e h => hN ⟨e, h, rfl⟩
  have hop : ∀ {Φ : Frame} {op : Expr}, GoodP w A ⟨Φ, op⟩ → Φ.bound.length + 1 ≤ N := by
    intro Φ op hg
    obtain ⟨Γ, ops, a, ho⟩ := good_occR hg
    have hs := occR_size hN' ho
    have h1 : 1 ≤ sizeOf op := by cases op <;> simp +arith
    simp only [Frame.operators, List.length_map] at hs
    omega
  refine (((Finset.finite_toSet (Finset.range (N + 1))).biUnion fun n _ =>
    frames_at hL hS hI n).union hS.frame).subset ?_
  rintro Φ ⟨hf, hi, ho⟩
  have key : S.frame Φ ∨ Φ.bound.length ≤ N := by
    cases hf with
    | start h => exact Or.inl h
    | base h ow => exact Or.inr (by simp [Instance.frameOf, Frame.bound])
    | unknown hf hg hb => exact Or.inr (by simpa [Frame.extend, Frame.bound] using hop hg)
    | element hf hg hb => exact Or.inr (by simpa [Frame.extend, Frame.bound] using hop hg)
  rcases key with h | h
  · exact Or.inr ⟨h, ho⟩
  · refine Or.inl (Set.mem_biUnion (x := Φ.bound.length) ?_ ⟨hf, hi, rfl, ho⟩)
    simp only [Finset.coe_range, Set.mem_Iio]
    omega

/-- The places at the made frames of finitely many instances are finitely many. -/
theorem places_finite (hL : ListsFinite w A S) (hS : StartFinite w S) {I : Set Instance}
    (hI : I.Finite) : {π | MadeP w A S π ∧ π.frame.instance ∈ I}.Finite := by
  refine (((frames_finite hL hS hI).prod (exprs_finite w.ctx.prog)).image
    fun x => (⟨x.1, x.2⟩ : Place)).subset ?_
  rintro π ⟨⟨hg, hf⟩, hi⟩
  exact ⟨(π.frame, π.expr), ⟨⟨hf, hi, good_owner hg⟩, good_hasExpr hg⟩, rfl⟩

/-! ## The instances -/

/-- An instance that no application makes, or of the start. -/
def Based (w : World) (S : Start) (i : Instance) : Prop :=
  S.inst i ∨ i = .mk w.ctx.prog.root [] [] ∨
    ∃ d, w.ctx.prog.RowOf d ∧ i = .mk d rowPath []

/-- Concrete rows and applications both depend on an already made owner. -/
theorem made_cases {i : Instance} (h : MadeI w A S i) : Based w S i ∨
    (∃ (p : Instance) (l n j d : Nat), MadeI w A S p ∧
      w.ctx.req (p.path ++ [.label l]) = some (.rows n) ∧ j ≤ n ∧ w.ctx.prog.RowOf d ∧
      i = w.ctx.prog.rowInstance p l d j) ∨
    ∃ (Φ : Frame) (f n : Nat) (args : List (Nat × Expr)), MadeP w A S ⟨Φ, .apply f n args⟩ ∧
      i = .mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
        (args.map fun a => (a.1, .pending a.2 Φ)) := by
  cases h with
  | start h => exact Or.inl (Or.inl h)
  | root => exact Or.inl (Or.inr (Or.inl rfl))
  | pending hd => exact .inl (.inr (.inr ⟨_,hd,rfl⟩))
  | row hi hr _ hj hd => exact .inr (.inl ⟨_,_,_,_,_,hi,hr,hj,hd,rfl⟩)
  | apply hf hg => exact .inr (.inr ⟨_,_,_,_,⟨hg,hf⟩,rfl⟩)


/-- The instance of a made frame is made. -/
theorem made_instance (hS : ∀ {Φ}, S.frame Φ → S.inst Φ.instance) {Φ : Frame} (h : MadeF w A S Φ) :
    MadeI w A S Φ.instance := by
  obtain ⟨n, hn⟩ : ∃ n, Φ.bound.length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing Φ with
  | _ n ih =>
    subst hn
    cases h with
    | start h => exact .start (hS h)
    | base hi => exact hi
    | @unknown Φ _ _ _ hf =>
      have h := ih Φ.bound.length (by simp [Frame.extend, Frame.bound]) hf rfl
      exact h
    | @element Φ _ _ _ _ _ _ _ hf =>
      have h := ih Φ.bound.length (by simp [Frame.extend, Frame.bound]) hf rfl
      exact h

/-- The definitions that lists of rows are of are finitely many. -/
theorem rowOf_finite (P : Program) : {d | P.RowOf d}.Finite := by
  refine ((List.finite_toSet P.definitions).biUnion fun D _ =>
    (List.finite_toSet D.members).biUnion fun m _ => Set.Finite.union
      (Set.Subsingleton.finite (s := {d | m.ty = .list (.inst {d})}) ?_)
      (Set.Subsingleton.finite (s := {d | m.ty = .list (.row d)}) ?_)).subset ?_
  · rintro a (ha : _ = _) b (hb : _ = _)
    rw [ha] at hb
    simpa using hb
  · rintro a (ha : _ = _) b (hb : _ = _)
    rw [ha] at hb
    simpa using hb
  · rintro d ⟨D, hD, m, hm, h⟩
    exact Set.mem_biUnion (show D ∈ {D | D ∈ P.definitions} from hD)
      (Set.mem_biUnion (show m ∈ {m | m ∈ D.members} from hm) h)

/-- The made instances that no application makes are finitely many. -/
theorem based_finite (hS : StartFinite w S) : {i | Based w S i}.Finite := by
  refine (hS.inst.union ((Set.finite_singleton (Instance.mk w.ctx.prog.root [] [])).union
    ((rowOf_finite w.ctx.prog).image fun d => Instance.mk d rowPath []))).subset ?_
  rintro i (hi | rfl | ⟨d,hd,rfl⟩)
  · exact .inl hi
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨_,hd,rfl⟩)

def rowChildren (w : World) (i : Instance) : Set Instance :=
  ⋃ l ∈ {l | w.ctx.req (i.path ++ [.label l]) ≠ none},
    ⋃ n ∈ {n | w.ctx.req (i.path ++ [.label l]) = some (.rows n)},
      (fun x : Nat × Nat => w.ctx.prog.rowInstance i l x.2 x.1) ''
        ({j | j ≤ n} ×ˢ {d | w.ctx.prog.RowOf d})

theorem children_finite (hr : {k | w.ctx.req k ≠ none}.Finite) (i : Instance) :
    (rowChildren w i).Finite := by
  have inj : Function.Injective (fun l => i.path ++ [Segment.label l]) := by
    intro x y he
    simpa using he
  refine (hr.preimage inj.injOn).biUnion fun l _ => ?_
  refine Set.Finite.biUnion ?_ fun n _ =>
    ((Set.finite_le_nat n).prod (rowOf_finite w.ctx.prog)).image _
  refine Set.Subsingleton.finite fun a ha b hb => ?_
  exact by simpa using (Eq.trans (Eq.symm ha) hb : some (ReqVal.rows a) = some (.rows b))

/-- An application is of a definition with a smaller number, in a definition of the program. -/
def Acyclic (w : World) (A : Annotations) : Prop :=
  ∀ {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}, GoodP w A ⟨Φ, .apply f n args⟩ →
    w.ctx.prog.dnum A f < w.ctx.prog.dnum A Φ.instance.definition ∧
      w.ctx.prog.dnum A Φ.instance.definition < w.ctx.prog.definitions.length

/-- The extra slot between successive row depths covers a reset to any definition. -/
noncomputable def instanceDepth (w : World) (A : Annotations) (i : Instance) : Nat :=
  (w.ctx.keysBelow [] - w.ctx.keysBelow i.path) * (w.ctx.prog.definitions.length + 1) +
    (w.ctx.prog.definitions.length - w.ctx.prog.dnum A i.definition)

theorem insts_finite (hL : ListsFinite w A S) (ha : Acyclic w A) (hS : StartFinite w S)
    (hr : {k | w.ctx.req k ≠ none}.Finite) : ∀ n : Nat,
    {i | MadeI w A S i ∧ instanceDepth w A i < n}.Finite
  | 0 => Set.finite_empty.subset fun _ hi => (Nat.not_lt_zero _ hi.2).elim
  | n + 1 => by
    have hI := insts_finite hL ha hS hr n
    have hA := (places_finite hL hS hI).image fun π => match π.expr with
      | .apply f n args => Instance.mk f
          (π.frame.instance.path ++ [Segment.application n] ++
            π.frame.positions.map Segment.position)
          (args.map fun a : Nat × Expr => (a.1, Thunk.pending a.2 π.frame))
      | _ => π.frame.instance
    have hR := hI.biUnion fun i _ => children_finite (w := w) hr i
    refine ((based_finite hS).union (hR.union hA)).subset ?_
    rintro i ⟨hi,hd⟩
    rcases made_cases hi with hb | ⟨p,l,r,j,d,hp,hk,hj,hd',rfl⟩ | ⟨Φ,f,n',args,hp,rfl⟩
    · exact .inl hb
    · have hkey : w.ctx.req (p.path ++ [.label l]) ≠ none := by simp [hk]
      have drop := Ctx.keysBelow_row_lt hr (j := j) hkey
      have top : w.ctx.keysBelow p.path ≤ w.ctx.keysBelow [] := by
        simpa using Ctx.keysBelow_append hr [] p.path
      have gap := Nat.mul_le_mul_right (w.ctx.prog.definitions.length + 1)
        (show w.ctx.keysBelow [] - w.ctx.keysBelow p.path + 1 ≤
          w.ctx.keysBelow [] - w.ctx.keysBelow (p.path ++ [.label l,.position j]) by omega)
      rw [Nat.add_mul,one_mul] at gap
      refine .inr (.inl (Set.mem_biUnion (x := p) ⟨hp,?_⟩
        (Set.mem_biUnion (x := l) hkey (Set.mem_biUnion (x := r) hk ⟨(j,d),⟨hj,hd'⟩,rfl⟩))))
      simp only [instanceDepth,Program.rowInstance,Instance.path,Instance.definition] at hd gap ⊢
      omega
    · have h1 := ha hp.1
      refine .inr (.inr ⟨⟨Φ,.apply f n' args⟩,⟨hp,made_instance hS.closed hp.2,?_⟩,rfl⟩)
      have le := Ctx.keysBelow_append hr Φ.instance.path
        ([.application n'] ++ Φ.positions.map .position)
      rw [← List.append_assoc] at le
      have gap := Nat.mul_le_mul_right (w.ctx.prog.definitions.length + 1)
        (Nat.sub_le_sub_left le (w.ctx.keysBelow []))
      simp only [instanceDepth,Instance.definition,Instance.path] at hd h1 gap ⊢
      omega

/-- The made instances are finitely many. -/
theorem insts_all (hL : ListsFinite w A S) (ha : Acyclic w A) (hS : StartFinite w S)
    (hr : {k | w.ctx.req k ≠ none}.Finite) : {i | MadeI w A S i}.Finite := by
  refine (insts_finite hL ha hS hr ((w.ctx.keysBelow [] + 1) *
    (w.ctx.prog.definitions.length + 1))).subset ?_
  intro i hi
  refine ⟨hi,?_⟩
  have := Nat.mul_le_mul_right (w.ctx.prog.definitions.length + 1)
    (Nat.sub_le (w.ctx.keysBelow []) (w.ctx.keysBelow i.path))
  unfold instanceDepth
  rw [Nat.add_mul,one_mul]
  omega

/-- **The places that a query may make are finitely many.** -/
theorem made_finite (hL : ListsFinite w A S) (ha : Acyclic w A) (hS : StartFinite w S)
    (hr : {k | w.ctx.req k ≠ none}.Finite) : {π | MadeP w A S π}.Finite :=
  (places_finite hL hS (insts_all hL ha hS hr)).subset fun _ h => ⟨h, made_instance hS.closed h.2⟩

/-! ## What a frame is made of -/

/-- What is in a part of a frame is finitely many parts. -/
theorem within_finite : ∀ (n : Nat) (y : Bit), sizeOf y ≤ n → {x : Bit | x.Within y}.Finite
  | 0, y, h => by
    exfalso
    cases y <;> simp at h
  | n + 1, y, h => by
    have hp : (⋃ p ∈ {p | p ∈ y.parts}, {x : Bit | x.Within p}).Finite :=
      (List.finite_toSet y.parts).biUnion fun p hp => within_finite n p (by
        have := parts_lt hp
        omega)
    refine ((Set.finite_singleton y).union hp).subset fun x hx => ?_
    rcases Relation.ReflTransGen.cases_tail hx with rfl | ⟨z, hz, hzy⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_biUnion (show z ∈ {p | p ∈ y.parts} from hzy) hz)

/-- The start of a frame is finite. -/
theorem start_finite (w : World) (Φ : Frame) : StartFinite w Φ.start where
  inst := (within_finite _ (.frame Φ) le_rfl).preimage (f := Bit.inst)
    fun _ _ _ _ h => by cases h; rfl
  frame := ((within_finite _ (.frame Φ) le_rfl).preimage (f := Bit.frame)
    fun _ _ _ _ h => by cases h; rfl).subset fun _ h => h.1
  closed := fun {Ψ} (h : Bit.Within (.frame Ψ) (.frame Φ)) => by
    have h1 : Bit.inst Ψ.instance ∈ (Bit.frame Ψ).parts := by
      cases Ψ
      simp [Bit.parts, Frame.instance]
    exact Relation.ReflTransGen.head h1 h

end Lemma.Ir.Works
