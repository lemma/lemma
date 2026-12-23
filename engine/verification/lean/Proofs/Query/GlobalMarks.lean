module
public import Proofs.Query.DirectChildren

public import Proofs.Query.GlobalWalkReads
public import Proofs.Query.WaySize

/-! **The loops of the global walk that read no record** (`world.rs`): whether an application or a
member of a definition leads to a unit (`applies_lead`, `member_at`), copies of the instances reached
(`push_reached`), and the marks of the instances on a way to one with an own place (`try_own_reads`,
`want_parents`) with the places that the steps to them read (`try_step_reads`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Globals

open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Link.QueryWorld (slice_index_usize_ok count_set_true count_set_true_le
  getElem?_set_true)

/-! ## What leads to a unit -/

/-- **`Ctx::definition`** of a definition of the program. -/
theorem ctx_definition_spec {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (d : Usize) {D : Definition} (hD : P.definitions[d.val]? = some D) :
    eval.context.Ctx.definition ctx d ⦃ r => ∃ rd, r = some rd ∧
      ctx.program.definitions.val[d.val]? = some rd ∧ DefRep ctx.program.exprs.nodes.val rd D ⦄ := by
  have h1 := given_forall₂_getElem? hp.1 d.val
  rw [hD] at h1
  cases hrd : ctx.program.definitions.val[d.val]? with
  | none => rw [hrd] at h1; simp at h1
  | some rd =>
    rw [hrd] at h1
    have hlt : d.val < ctx.program.definitions.val.length := (List.getElem?_eq_some_iff.mp hrd).1
    unfold eval.context.Ctx.definition
    have hlt' : d < alloc.vec.Vec.len ctx.program.definitions := by simpa using hlt
    simp only [hlt', ↓reduceIte]
    rw [HeapSpec.vec_index_ok hrd, bind_ok, spec_ok]
    exact ⟨rd, rfl, rfl, h1⟩

/-- The member `mm` is a `given` list of rows of the definition `f`, from which a way leads to a
unit (`leads`): `leads_rows`. -/
def RowLead (leads : List Bool) (mm : MemberDecl) : Prop :=
  ∃ f, (mm.ty = .list (.inst {f}) ∨ mm.ty = .list (.row f)) ∧ leads[f]? = some true ∧
    mm.expr.IsGiven

/-- **`member_at`**: the label of the member at `mi`, whether it is a `given` list of rows that
leads to a unit, and whether it is the first member of its label. -/
theorem member_at_spec {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d mi : Usize) {D : Definition}
    (hD : P.definitions[d.val]? = some D) (hmi : mi.val < D.members.length) (leads : Slice Bool) :
    eval.query.world.member_at ctx d mi leads ⦃ r => ∃ mm, D.members[mi.val]? = some mm ∧
      r.1.val = mm.label ∧ (r.2.1 = true ↔ RowLead leads.val mm) ∧
      (r.2.2 = true ↔ D.members.findIdx? (fun y => decide (y.label = mm.label)) = some mi.val) ⦄ := by
  unfold eval.query.world.member_at
  refine spec_bind (ctx_definition_spec hp d hD) ?_
  rintro o ⟨rd, rfl, hrd, hdr⟩
  dsimp only
  have hml : mi.val < rd.members.val.length := by rw [hdr.1.length_eq]; exact hmi
  obtain ⟨rm, hrm⟩ : ∃ rm, rd.members.val[mi.val]? = some rm :=
    ⟨_, List.getElem?_eq_getElem hml⟩
  obtain ⟨mm, hmm⟩ : ∃ mm, D.members[mi.val]? = some mm := ⟨_, List.getElem?_eq_getElem hmi⟩
  have hrep : MemberRep ctx.program.exprs.nodes.val rm mm := by
    have := given_forall₂_getElem? hdr.1 mi.val
    rw [hrm, hmm] at this
    exact this
  rw [HeapSpec.vec_index_ok hrm, bind_ok]
  -- `leads_rows`
  have hlr : eval.query.world.leads_rows ctx rm leads ⦃ b => b = true ↔ RowLead leads.val mm ⦄ := by
    unfold eval.query.world.leads_rows
    refine spec_bind (Encode.row_definition_agree rm.ty mm.ty hrep.2.1) ?_
    rintro o ⟨hn, hs⟩
    cases o with
    | none =>
      rw [spec_ok]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨f, hf, -⟩
      exact hn rfl f hf
    | some f =>
      have hty := hs f rfl
      have huniq : ∀ f', (mm.ty = .list (.inst {f'}) ∨ mm.ty = .list (.row f')) → f' = f.val := by
        intro f' hf'
        rcases hty with h | h <;> rcases hf' with h' | h' <;> rw [h] at h' <;>
          simp_all [Finset.singleton_inj]
      dsimp only
      by_cases hfl : f < Slice.len leads
      · simp only [hfl, ↓reduceIte]
        have hfl' : f.val < leads.val.length := by simpa using hfl
        obtain ⟨b, hb⟩ : ∃ b, leads.val[f.val]? = some b := ⟨_, List.getElem?_eq_getElem hfl'⟩
        rw [slice_index_usize_ok _ _ hb, bind_ok]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
          rintro ⟨f', hf', hl', -⟩
          rw [huniq f' hf', hb] at hl'
          cases hl'
        | true =>
          simp only [↓reduceIte]
          refine spec_mono (Encode.is_given_agree ctx rm mm hrep) ?_
          intro g hg
          rw [hg]
          exact ⟨fun h => ⟨f.val, hty, hb, h⟩, fun ⟨_, _, _, h⟩ => h⟩
      · simp only [hfl, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨f', hf', hl', -⟩
        rw [huniq f' hf'] at hl'
        have := (List.getElem?_eq_some_iff.mp hl').1
        exact hfl (by simpa using this)
  have hfm : eval.context.Ctx.is_first_member ctx d rm.label mi ⦃ b =>
      b = true ↔ D.members.findIdx? (fun y => decide (y.label = mm.label)) = some mi.val ⦄ := by
    unfold eval.context.Ctx.is_first_member
    refine spec_bind (given_member_index hT d rm.label) ?_
    intro o ho
    rw [hrd] at ho
    have hrel := findIdx?_rel hdr.1 (p := fun x => decide (x.label = rm.label))
      (q := fun y => decide (y.label = mm.label)) (fun a b hab => by
        have h1 := hab.1.1
        have h2 := hrep.1.1
        simp only [decide_eq_decide]
        constructor
        · intro h; rw [← h1, h]; exact h2
        · intro h; exact UScalar.eq_of_val_eq (by rw [h1, h, h2]))
    dsimp only at ho
    rw [hrel] at ho
    cases o with
    | none => simp only [spec_ok]; rw [← ho]; simp
    | some k =>
      simp only [spec_ok, decide_eq_true_eq]
      simp only [Option.map_some] at ho
      rw [← ho]
      exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq (Option.some.inj h)⟩
  refine spec_bind hlr ?_
  intro b hb
  refine spec_bind hfm ?_
  intro c hc
  rw [spec_ok]
  exact ⟨mm, hmm, hrep.1.1, hb, hc⟩

/-- **`member_count`** of a definition of the program. -/
theorem member_count_spec {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (d : Usize) {D : Definition} (hD : P.definitions[d.val]? = some D) :
    eval.query.world.member_count ctx d ⦃ n => n.val = D.members.length ⦄ := by
  unfold eval.query.world.member_count
  refine spec_bind (ctx_definition_spec hp d hD) ?_
  rintro o ⟨rd, rfl, -, hdr⟩
  rw [spec_ok]
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]
  exact hdr.1.length_eq

/-- The application `n` of the definition `d` applies a definition `f` from which a way leads to a
unit (`leads`). -/
def AppliesLead (P : Program) (A : Annotations) (leads : List Bool) (d n : Nat) : Prop :=
  ∃ l f args, (Evidence.ofPlan P A).application d n = some (l, .apply f n args) ∧
    leads[f]? = some true

/-- **`applies_lead`**, when every applied definition has its entry in `leads`. -/
theorem applies_lead_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (hc : RoomUnit.AppAgree ctx P A) (d n : Usize) (leads : Slice Bool)
    (hl : ∀ l f args, (Evidence.ofPlan P A).application d.val n.val =
      some (l, .apply f n.val args) → f < leads.val.length) :
    eval.query.world.applies_lead ctx d n leads ⦃ b =>
      b = true ↔ AppliesLead P A leads.val d.val n.val ⦄ := by
  unfold eval.query.world.applies_lead
  refine spec_bind (hc.agree d n) ?_
  rintro o ⟨hn, hs⟩
  cases o with
  | none =>
    rw [spec_ok]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨l, f, args, he, -⟩
    exact hn rfl l _ he
  | some f =>
    obtain ⟨l, args, he⟩ := hs f rfl
    have hfl : f.val < leads.val.length := hl l f.val args he
    obtain ⟨b, hb⟩ : ∃ b, leads.val[f.val]? = some b := ⟨_, List.getElem?_eq_getElem hfl⟩
    dsimp only
    rw [slice_index_usize_ok _ _ hb, spec_ok]
    constructor
    · rintro rfl
      exact ⟨l, f.val, args, he, hb⟩
    · rintro ⟨l', f', args', he', hb'⟩
      have e : Expr.apply f.val n.val args = .apply f' n.val args' := by
        have := he.symm.trans he'
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        exact this.2
      simp only [Expr.apply.injEq] at e
      rw [← e.1, hb] at hb'
      exact Option.some.inj hb'

/-! ## Sets of places -/

/-- The ids of a set stand for places of the table. -/
def ReadsOk (ps : List Place) (s : eval.query.table.IdSet) : Prop := ∃ S, PlacesOf ps s S

/-- A set of ids holds the place `σ`. -/
def Reads (ps : List Place) (s : eval.query.table.IdSet) (σ : Place) : Prop :=
  ∃ S, PlacesOf ps s S ∧ S σ

theorem _root_.Lemma.Link.WorldEnsure.PlacesOf.reads {ps : List Place} {s : eval.query.table.IdSet} {S : Place → Prop}
    (h : PlacesOf ps s S) (σ : Place) : Reads ps s σ ↔ S σ := by
  constructor
  · rintro ⟨S', ⟨xs', h1, -, h3⟩, hσ⟩
    obtain ⟨xs, h1', -, h3'⟩ := h
    have : xs = xs' := h1'.1.symm.trans h1.1
    subst this
    exact (h3' σ).mpr ((h3 σ).mp hσ)
  · exact fun hσ => ⟨S, h, hσ⟩

theorem ReadsOk.places {ps : List Place} {s : eval.query.table.IdSet} (h : ReadsOk ps s) :
    PlacesOf ps s (Reads ps s) := by
  obtain ⟨S, hS⟩ := h
  exact hS.congr fun σ => hS.reads σ

/-- `IdSet::insert_all` of sets of places. -/
theorem _root_.Lemma.Link.WorldEnsure.PlacesOf.insert_all {ps : List Place} {s t : eval.query.table.IdSet} {S T : Place → Prop}
    (hs : PlacesOf ps s S) (ht : PlacesOf ps t T) (hroom : ps.length ≤ heapRoom + 1) :
    eval.query.table.IdSet.insert_all s t ⦃ r => PlacesOf ps r.2 fun σ => S σ ∨ T σ ⦄ := by
  have hbig := usize_big
  have h1 := hs.length
  have h2 := ht.length
  obtain ⟨xs, hx, hxl, hS⟩ := hs
  obtain ⟨ys, hy, hyl, hT⟩ := ht
  rw [idSetRep_length hx] at h1
  rw [idSetRep_length hy] at h2
  refine spec_mono (idSet_insert_all_spec hx hy (by omega)) ?_
  rintro ⟨_, r⟩ ⟨-, hr⟩
  refine ⟨_, hr, fun x h => (mem_idUnion.mp h).elim (hxl x) (hyl x), fun σ => ?_⟩
  simp only [mem_idUnion, or_and_right, exists_or, hS, hT]

theorem _root_.Lemma.Link.WorldEnsure.PlacesOf.is_empty {ps : List Place} {s : eval.query.table.IdSet} {S : Place → Prop}
    (hs : PlacesOf ps s S) :
    eval.query.table.IdSet.is_empty s ⦃ b => (¬ b) = true ↔ ∃ σ, S σ ⦄ := by
  obtain ⟨xs, hx, hxl, hS⟩ := hs
  refine spec_mono (idSet_is_empty_spec hx) ?_
  rintro b rfl
  cases xs with
  | nil => simp [hS]
  | cons x xs =>
    have := hxl x (by simp)
    simp only [List.isEmpty_cons, Bool.false_eq_true, not_false_eq_true, true_iff]
    exact ⟨ps[x], (hS _).mpr ⟨x, by simp, List.getElem?_eq_getElem this⟩⟩

/-! ## `push_reached` -/

/-- A copy of an instance reached: the same cell, and a set of the same places. -/
def SameReached (ps : List Place) (y a : eval.query.world.Reached) : Prop :=
  y.«instance» = a.«instance» ∧ PlacesOf ps y.reads (Reads ps a.reads)

/-- **`push_reached`**: `into` followed by a copy of each instance of `add`. -/
theorem push_reached_spec {ps : List Place} (into : alloc.vec.Vec eval.query.world.Reached)
    (add : Slice eval.query.world.Reached) (hadd : ∀ a ∈ add.val, ReadsOk ps a.reads)
    (hps : ps.length ≤ heapRoom + 1)
    (hroom : into.val.length + add.val.length + 1 ≤ Usize.max) :
    Lemma.Link.WorldStorage.directPush into add ⦃ r => ∃ ys, r.val = into.val ++ ys ∧
      List.Forall₂ (SameReached ps) ys add.val ⦄ := by
  unfold Lemma.Link.WorldStorage.directPush eval.query.world.try_push_reached eval.query.world.try_push_reached_loop
  refine spec_bind (Pₘ := fun res => res.1 = .Ok () ∧ ∃ ys, res.2.1.val = into.val ++ ys ∧
      List.Forall₂ (SameReached ps) ys add.val) ?_ ?_
  swap
  ·
    rintro ⟨_,out1,⟨⟩⟩ ⟨hv,h⟩
    dsimp only at hv h
    subst_vars
    simpa only [uncurry,plan.types.copied,bind_ok,spec_ok] using h
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.query.world.Reached × Unit × Usize =>
      add.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ add.val.length ∧ ∃ ys, q.1.val = into.val ++ ys ∧
      List.Forall₂ (SameReached ps) ys (add.val.take q.2.2.val))
  · rintro ⟨out, ⟨⟩, i⟩ ⟨hi, ys, hout, hys⟩
    dsimp only at hi hout hys ⊢
    unfold eval.query.world.try_push_reached_loop.body
    by_cases hlt : i < Slice.len add
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < add.val.length := by simpa using hlt
      obtain ⟨a, ha⟩ : ∃ a, add.val[i.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [slice_index_usize_ok _ _ ha, bind_ok]
      rw [WorldStorage.try_copy_eq,Std.bind_assoc]
      refine spec_bind ((hadd a (List.mem_of_getElem? ha)).places.copy hps) ?_
      intro rd hrd
      have hysl : ys.length = i.val := by
        rw [hys.length_eq, List.length_take]; omega
      have hol : out.val.length < Usize.max := by rw [hout]; simp; omega
      obtain ⟨out1, ho1, ho1v⟩ := Lemma.Link.gv_push_ok out { a with reads := rd } hol
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        Lemma_irPlanTypingSlot.store,Std.bind_assoc]
      rw [ho1, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi2, bind_ok, spec_ok]
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      dsimp only
      refine ⟨⟨by omega, ys ++ [{ a with reads := rd }], by simp [ho1v, hout], ?_⟩, by omega⟩
      rw [hi2', List.take_add_one, ha]
      exact List.rel_append hys (List.Forall₂.cons ⟨rfl, hrd⟩ .nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = add.val.length := by
        have : ¬ i.val < add.val.length := by simpa using hlt
        omega
      rw [hie, List.take_length] at hys
      exact ⟨trivial, ys, hout, hys⟩
  · exact ⟨by simp, [], by simp, by simp⟩

/-! ## The marks -/

/-- A step of a walk: from an instance to a child, by their places in the walk, with the places it
reads. -/
abbrev StepE := Usize × Usize × eval.query.table.IdSet

/-- **`try_own_reads`**: the own places of every instance in `out`, and whether each has one. -/
theorem own_reads_spec {ps : List Place} (hps : ps.length ≤ heapRoom + 1)
    (own : Slice eval.query.table.IdSet) (hown : ∀ s ∈ own.val, ReadsOk ps s)
    {out : eval.query.table.IdSet} {S : Place → Prop} (ho : PlacesOf ps out S) :
    eval.query.world.try_own_reads Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _) own out () ⦃ res =>
      ∃ v, res.1 = .Ok v ∧ v.val.length = own.val.length ∧
      (∀ (k : Nat) s, own.val[k]? = some s → (v.val[k]? = some true ↔ ∃ σ, Reads ps s σ)) ∧
      PlacesOf ps res.2.1 fun σ => S σ ∨ ∃ s ∈ own.val, Reads ps s σ ⦄ := by
  unfold eval.query.world.try_own_reads eval.query.world.try_own_reads_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.table.IdSet × Unit × alloc.vec.Vec Bool × Usize =>
      own.val.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ own.val.length ∧ q.2.2.1.val.length = q.2.2.2.val ∧
      (∀ (k : Nat) s, k < q.2.2.2.val → own.val[k]? = some s →
        (q.2.2.1.val[k]? = some true ↔ ∃ σ, Reads ps s σ)) ∧
      PlacesOf ps q.1 fun σ => S σ ∨ ∃ s ∈ own.val.take q.2.2.2.val, Reads ps s σ)
  · rintro ⟨out1, ⟨⟩, wanted, k⟩ ⟨hk, hlen, hw, hout⟩
    dsimp only at hk hlen hw hout ⊢
    unfold eval.query.world.try_own_reads_loop.body
    have hmax := own.property
    by_cases hlt : k < Slice.len own
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < own.val.length := by simpa using hlt
      obtain ⟨s, hs⟩ : ∃ s, own.val[k.val]? = some s := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hsp := (hown s (List.mem_of_getElem? hs)).places
      rw [slice_index_usize_ok _ _ hs, bind_ok]
      refine spec_bind hsp.is_empty ?_
      intro b hb
      obtain ⟨wanted1, hw1, hw1v⟩ := Lemma.Link.gv_push_ok wanted (¬ b) (by rw [hlen]; omega)
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        Lemma_irPlanTypingSlot.store,Std.bind_assoc]
      rw [hw1,bind_ok]
      rw [Lemma.Size.try_insert_all_eq,Std.bind_assoc]
      refine spec_bind (hout.insert_all hsp hps) ?_
      rintro ⟨_, out2⟩ hout2
      dsimp only at hout2
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
      simp only [uncurry,bind_ok]
      rw [hk1, bind_ok, spec_ok]
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      dsimp only
      refine ⟨⟨by omega, by simp [hw1v, hlen, hk1'], fun j t hj ht => ?_, hout2.congr fun σ => ?_⟩,
        by omega⟩
      · rcases Nat.lt_or_ge j k.val with h | h
        · rw [hw1v, List.getElem?_append_left (by omega)]
          exact hw j t h ht
        · have : j = k.val := by omega
          subst this
          rw [hs] at ht
          cases ht
          rw [hw1v, List.getElem?_append_right (by omega)]
          simpa [hlen] using hb
      · rw [hk1', List.take_add_one, hs]
        simp only [Option.toList_some, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | ⟨t, h | rfl, h'⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr ⟨t, h, h'⟩)
          · exact Or.inr h'
        · rintro ((h | ⟨t, h, h'⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨t, Or.inl h, h'⟩
          · exact Or.inr ⟨s, Or.inr rfl, h⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : k.val = own.val.length := by
        have : ¬ k.val < own.val.length := by simpa using hlt
        omega
      rw [hie] at hw hout hlen
      rw [List.take_length] at hout
      exact ⟨wanted,rfl,hlen, fun j s hs => hw j s (List.getElem?_eq_some_iff.mp hs).1 hs, hout⟩
  · exact ⟨by simp, by simp [alloc.vec.Vec.new], by simp, ho.congr (by simp)⟩

/-- An instance that is marked, or with steps on a way to one that is. -/
inductive Marked (steps : List StepE) (U : Nat → Prop) : Nat → Prop where
  | own {k : Nat} (h : U k) : Marked steps U k
  | step {e : StepE} (h : e ∈ steps) (hx : Marked steps U e.2.1.val) : Marked steps U e.1.val

/-- One pass of `want_parents` over the steps. -/
theorem want_pass_spec (steps : Slice StepE) (U : Nat → Prop) (w0 : Slice Bool)
    (hE : ∀ e ∈ steps.val, e.1.val < w0.val.length ∧ e.2.1.val < w0.val.length)
    (hs0 : ∀ j : Nat, w0.val[j]? = some true → Marked steps.val U j) :
    eval.query.world.want_parents_loop0_loop0 steps w0 false 0#usize ⦃ r =>
      r.1.val.length = w0.val.length ∧
      (∀ j : Nat, w0.val[j]? = some true → r.1.val[j]? = some true) ∧
      (∀ j : Nat, r.1.val[j]? = some true → Marked steps.val U j) ∧
      (r.2 = false → r.1.val = w0.val ∧ ∀ e ∈ steps.val, w0.val[e.2.1.val]? = some true →
        w0.val[e.1.val]? = some true) ∧
      (r.2 = true → r.1.val.count false < w0.val.count false) ⦄ := by
  unfold eval.query.world.want_parents_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : Slice Bool × Bool × Usize => steps.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ steps.val.length ∧ q.1.val.length = w0.val.length ∧
      (∀ j : Nat, w0.val[j]? = some true → q.1.val[j]? = some true) ∧
      (∀ j : Nat, q.1.val[j]? = some true → Marked steps.val U j) ∧
      (q.2.1 = false → q.1.val = w0.val ∧ ∀ e ∈ steps.val.take q.2.2.val,
        w0.val[e.2.1.val]? = some true → w0.val[e.1.val]? = some true) ∧
      (q.2.1 = true → q.1.val.count false < w0.val.count false))
  · rintro ⟨w, ch, s⟩ ⟨hs, hlen, hmono, hsound, hf, ht⟩
    dsimp only at hs hlen hmono hsound hf ht ⊢
    unfold eval.query.world.want_parents_loop0_loop0.body
    have hmax := steps.property
    by_cases hlt : s < Slice.len steps
    · simp only [hlt, ↓reduceIte]
      have hlt' : s.val < steps.val.length := by simpa using hlt
      obtain ⟨e, he⟩ : ∃ e, steps.val[s.val]? = some e := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hem := List.mem_of_getElem? he
      obtain ⟨h1, h2⟩ := hE e hem
      rw [slice_index_usize_ok _ _ he, bind_ok]
      obtain ⟨a, b, is⟩ := e
      dsimp only at h1 h2
      simp only [Std.uncurry_apply_pair]
      obtain ⟨vb, hvb⟩ : ∃ v, w.val[b.val]? = some v :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨va, hva⟩ : ∃ v, w.val[a.val]? = some v :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨s1, hs1, hs1v⟩ := usize_add_ok (x := s) (y := 1#usize) (by simp; omega)
      have hs1' : s1.val = s.val + 1 := by simpa using hs1v
      rw [slice_index_usize_ok _ _ hvb, bind_ok]
      have htake : steps.val.take s1.val = steps.val.take s.val ++ [(a, b, is)] := by
        rw [hs1', List.take_add_one, he]; rfl
      have keep : (w.val[b.val]? = some true → w.val[a.val]? = some true) →
          (s1.val ≤ steps.val.length ∧ w.val.length = w0.val.length ∧
          (∀ j : Nat, w0.val[j]? = some true → w.val[j]? = some true) ∧
          (∀ j : Nat, w.val[j]? = some true → Marked steps.val U j) ∧
          (ch = false → w.val = w0.val ∧ ∀ e ∈ steps.val.take s1.val,
            w0.val[e.2.1.val]? = some true → w0.val[e.1.val]? = some true) ∧
          (ch = true → w.val.count false < w0.val.count false)) := by
        intro hab
        refine ⟨by omega, hlen, hmono, hsound, fun hc => ⟨(hf hc).1, fun e he => ?_⟩, ht⟩
        rw [htake] at he
        rcases List.mem_append.mp he with he | he
        · exact (hf hc).2 e he
        · rw [List.mem_singleton.mp he, ← (hf hc).1]
          exact hab
      cases vb with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hs1, bind_ok, spec_ok]
        exact ⟨keep (by rw [hvb]; simp), by dsimp only; omega⟩
      | true =>
        simp only [↓reduceIte]
        rw [slice_index_usize_ok _ _ hva, bind_ok]
        cases va with
        | true =>
          simp only [↓reduceIte]
          rw [hs1, bind_ok, spec_ok]
          exact ⟨keep fun _ => hva, by dsimp only; omega⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hup : Slice.update w a true = ok (w.set a true) := by
            unfold Slice.update
            rw [hva]
            rfl
          rw [hup, bind_ok, hs1, bind_ok, spec_ok]
          have hcnt := count_set_true w.val a.val hva
          refine ⟨⟨by dsimp only; omega, by
              simp only [Slice.set_val_eq, List.length_set]; exact hlen, fun j hj => ?_,
            fun j hj => ?_, fun h => (by cases h), fun _ => ?_⟩, by dsimp only; omega⟩
          · have hj' := hmono j hj
            simp only [Slice.set_val_eq]
            by_cases h : j = a.val
            · subst h
              rw [hva] at hj'
              cases hj'
            · rw [List.getElem?_set_ne (Ne.symm h)]
              exact hj'
          · simp only [Slice.set_val_eq] at hj
            rcases getElem?_set_true hj with ⟨rfl, -⟩ | ⟨-, h⟩
            · exact .step (e := (a, b, is)) hem (hsound _ hvb)
            · exact hsound j h
          · simp only [Slice.set_val_eq]
            cases ch with
            | false =>
              have := (hf rfl).1
              rw [this] at hcnt ⊢
              omega
            | true =>
              have := ht rfl
              omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : steps.val.length ≤ s.val := by simpa using hlt
      rw [List.take_of_length_le hie] at hf
      exact ⟨hlen, hmono, hsound, hf, ht⟩
  · exact ⟨by simp, rfl, fun _ h => h, hs0, fun _ => ⟨rfl, by simp⟩, fun h => by cases h⟩

/-- **`want_parents`**: the marks of every instance on a way to one that is marked. -/
theorem want_parents_spec (steps : Slice StepE) (w0 : Slice Bool)
    (hE : ∀ e ∈ steps.val, e.1.val < w0.val.length ∧ e.2.1.val < w0.val.length) :
    eval.query.world.want_parents steps w0 ⦃ w => w.val.length = w0.val.length ∧
      ∀ j : Nat, w.val[j]? = some true ↔
        Marked steps.val (fun k => w0.val[k]? = some true) j ⦄ := by
  unfold eval.query.world.want_parents eval.query.world.want_parents_loop0
  apply loop.spec_decr_nat
    (measure := fun q : Slice Bool × Bool =>
      2 * q.1.val.count false + if q.2 then 1 else 0)
    (inv := fun q => q.1.val.length = w0.val.length ∧
      (∀ j : Nat, w0.val[j]? = some true → q.1.val[j]? = some true) ∧
      (∀ j : Nat, q.1.val[j]? = some true →
        Marked steps.val (fun k => w0.val[k]? = some true) j) ∧
      (q.2 = false → ∀ e ∈ steps.val, q.1.val[e.2.1.val]? = some true →
        q.1.val[e.1.val]? = some true))
  · rintro ⟨w, ch⟩ ⟨hlen, hmono, hsound, hcl⟩
    dsimp only at hlen hmono hsound hcl ⊢
    unfold eval.query.world.want_parents_loop0.body
    cases ch with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨hlen, fun j => ⟨hsound j, fun h => ?_⟩⟩
      induction h with
      | own h => exact hmono _ h
      | step he _ ih => exact hcl rfl _ he ih
    | true =>
      simp only [↓reduceIte]
      refine spec_bind (want_pass_spec steps _ w (by rw [hlen]; exact hE) hsound) ?_
      rintro ⟨w1, ch1⟩ ⟨h1, h2, h3, h4, h5⟩
      dsimp only at h1 h2 h3 h4 h5
      simp only [uncurry, spec_ok]
      refine ⟨⟨h1.trans hlen, fun j hj => h2 j (hmono j hj), h3, fun hc => ?_⟩, ?_⟩
      · rw [(h4 hc).1]
        exact (h4 hc).2
      · cases ch1 with
        | false => rw [(h4 rfl).1]; simp
        | true => have := h5 rfl; simp only [↓reduceIte]; omega
  · exact ⟨rfl, fun _ h => h, fun _ h => .own h, fun h => by cases h⟩

/-- **`try_step_reads`**: the places that the steps to a marked instance read, in `out`. -/
theorem step_reads_spec {ps : List Place} (hps : ps.length ≤ heapRoom + 1)
    (steps : Slice StepE) (hsteps : ∀ e ∈ steps.val, ReadsOk ps e.2.2) (wanted : Slice Bool)
    (hE : ∀ e ∈ steps.val, e.2.1.val < wanted.val.length)
    {out : eval.query.table.IdSet} {S : Place → Prop} (ho : PlacesOf ps out S) :
    eval.query.world.try_step_reads Lemma_irEvalTableIndexBuffer steps wanted out () ⦃ res =>
      res.1 = .Ok () ∧
      PlacesOf ps res.2.1 fun σ => S σ ∨ ∃ e ∈ steps.val, wanted.val[e.2.1.val]? = some true ∧
        Reads ps e.2.2 σ ⦄ := by
  unfold eval.query.world.try_step_reads eval.query.world.try_step_reads_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.table.IdSet × Unit × Usize => steps.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ steps.val.length ∧
      PlacesOf ps q.1 fun σ => S σ ∨ ∃ e ∈ steps.val.take q.2.2.val,
        wanted.val[e.2.1.val]? = some true ∧ Reads ps e.2.2 σ)
  · rintro ⟨out1, ⟨⟩, s⟩ ⟨hs, hout⟩
    dsimp only at hs hout ⊢
    unfold eval.query.world.try_step_reads_loop.body
    have hmax := steps.property
    by_cases hlt : s < Slice.len steps
    · simp only [hlt, ↓reduceIte]
      have hlt' : s.val < steps.val.length := by simpa using hlt
      obtain ⟨e, he⟩ : ∃ e, steps.val[s.val]? = some e := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hem := List.mem_of_getElem? he
      have h2 := hE e hem
      have hsp := (hsteps e hem).places
      rw [slice_index_usize_ok _ _ he, bind_ok]
      obtain ⟨a, b, is⟩ := e
      dsimp only at h2 hsp
      simp only [Std.uncurry_apply_pair]
      obtain ⟨vb, hvb⟩ : ∃ v, wanted.val[b.val]? = some v := ⟨_, List.getElem?_eq_getElem h2⟩
      rw [slice_index_usize_ok _ _ hvb, bind_ok]
      obtain ⟨s1, hs1, hs1v⟩ := usize_add_ok (x := s) (y := 1#usize) (by simp; omega)
      have hs1' : s1.val = s.val + 1 := by simpa using hs1v
      have htake : steps.val.take s1.val = steps.val.take s.val ++ [(a, b, is)] := by
        rw [hs1', List.take_add_one, he]; rfl
      cases vb with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hs1, bind_ok, spec_ok]
        refine ⟨⟨by dsimp only; omega, hout.congr fun σ => ?_⟩, by dsimp only; omega⟩
        dsimp only
        rw [htake]
        simp [or_and_right, exists_or, hvb]
      | true =>
        simp only [↓reduceIte]
        rw [Lemma.Size.try_insert_all_eq,Std.bind_assoc]
        refine spec_bind (hout.insert_all hsp hps) ?_
        rintro ⟨_, out2⟩ hout2
        simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        rw [hs1, bind_ok, spec_ok]
        refine ⟨⟨by dsimp only; omega, hout2.congr fun σ => ?_⟩, by dsimp only; omega⟩
        dsimp only
        rw [htake]
        simp [or_and_right, exists_or, hvb, or_assoc]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : steps.val.length ≤ s.val := by simpa using hlt
      rw [List.take_of_length_le hie] at hout
      exact ⟨trivial,hout⟩
  · exact ⟨by simp, ho.congr (by simp)⟩

end Lemma.Link.Globals
