module

public import Proofs.Query.SizeRuns
public import Proofs.Query.WorldStage
public import Proofs.QueryCutRounds
public import Proofs.QueryDeeper

/-! What the rounds of `query` and `required` see is in the world that the specification follows (`Seen`):
the requests that widen a request, and the requests that a plan may accept. So the counts of that world
(`World.places`, `World.instances`, `World.runs`) bound what the rounds make. -/

@[expose] public section

open Classical

namespace Lemma.Size

open Lemma.Ir Lemma.Link Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

variable {c : Ctx} {S : Start} {n : Nat} {O : Place → Outcome → Prop} {E : Place → Thunk → Prop}
  {C : Place → Prop}

/-- The rounds over the requests that a plan may accept. -/
theorem seen_round (hS : Setup c c.ann) (T : Late.Settled c n O E C)
    (hT : Late.MadeTable (Late.round c n O E) c.ann S) :
    Seen (Late.round c n O E) ((c.accepting c.ann).deeper n) c.ann S := by
  have R := T.table.round hS
  have I := T.into
  have hgood : ∀ π, Late.GoodP (Late.round c n O E) c.ann π → Ir.GoodP ((c.accepting c.ann).deeper n) c.ann π :=
    fun π h => Fix.good_with (w := (c.acceptingCh fun _ => False).deeper n) (Ch := chOfA c c.ann)
      (Fix.good_of_with (w := (c.acceptingCh fun _ => False).deeper n)
        (Ch := (Late.round c n O E).Changes) h.1)
  have into : ∀ {π o}, Late.GoodP (Late.round c n O E) c.ann π → Late.MayOut (Late.round c n O E) π o →
      Ir.MayOut ((c.accepting c.ann).deeper n) π o := fun hg h => Deeper.mayOut (n := n) (Late.MayOut.into R I hg h)
  have hlist : ∀ {Φ : Frame} {op l b : Expr} {v : Value}, Late.GoodP (Late.round c n O E) c.ann ⟨Φ, op⟩ →
      op.bodyOp? = some (l, b) → ¬ (Late.round c n O E).Changes ⟨Φ, l⟩ →
      Late.MayOut (Late.round c n O E) ⟨Φ, l⟩ (.val v) →
      ¬ ((c.accepting c.ann).deeper n).Changes ⟨Φ, l⟩ ∧
        Ir.MayOut ((c.accepting c.ann).deeper n) ⟨Φ, l⟩ (.val v) := fun hg hb hn hv =>
    ⟨R.unchanged (π := ⟨_, _⟩) hg hb hn,
      into (R.ranked.operand hg (Or.inl (by simp [hb]))).1 hv⟩
  have hpres : ∀ {Φ : Frame} {op l b : Expr}, Late.GoodP (Late.round c n O E) c.ann ⟨Φ, op⟩ →
      op.bodyOp? = some (l, b) → Late.MayBePresent (Late.round c n O E) ⟨Φ, l⟩ →
        Ir.MayBePresent ((c.accepting c.ann).deeper n) ⟨Φ, l⟩ := fun hg hb ⟨o, h1, h2⟩ =>
    ⟨o, into (R.ranked.operand hg (Or.inl (by simp [hb]))).1 h1, h2⟩
  refine { ctx := rfl, out := into, elem := fun hg h => Deeper.elemFrom (n := n) (Late.ElemFrom.into R I hg h), top := fun {π} hg => ⟨?_, ?_⟩
           made := fun {π} h => ⟨hgood π h.1, ?_⟩, inst := fun {i} h => ?_, table := hT }
  · rintro ⟨o, h1, h2⟩
    exact ⟨o, into hg h1, h2⟩
  · rintro ⟨o, h1, h2⟩
    exact ((R.at π hg).cov (Deeper.mayOut (n := 0) h1)).elim (fun h => ⟨o, h, h2⟩) id
  · exact (Late.madeF_of_hold h.2).toIr (w' := (c.accepting c.ann).deeper n) (fun _ h => h) (fun _ h => h)
      rfl hgood hlist hpres
  · exact h.toIr (w' := (c.accepting c.ann).deeper n) (fun _ h => h) (fun _ h => h) rfl hgood hlist hpres

/-- The requests that widen a request. -/
theorem seen_wide (hT : Late.MadeTable (wide c) c.ann S) :
    Seen (wide c) (c.widening c.ann) c.ann S := by
  have hlist : ∀ {Φ : Frame} {op l b : Expr} {v : Value}, Late.GoodP (wide c) c.ann ⟨Φ, op⟩ →
      op.bodyOp? = some (l, b) → ¬ (wide c).Changes ⟨Φ, l⟩ → Late.MayOut (wide c) ⟨Φ, l⟩ (.val v) →
      ¬ (c.widening c.ann).Changes ⟨Φ, l⟩ ∧ Ir.MayOut (c.widening c.ann) ⟨Φ, l⟩ (.val v) :=
    fun _ _ hn hv => ⟨hn, (Late.mayOut_whole _).mp hv⟩
  refine { ctx := rfl, out := fun _ h => (Late.mayOut_whole _).mp h
           elem := fun _ h => (Late.elemFrom_whole _).mp h, top := fun {π} _ => ⟨?_, ?_⟩
           made := fun {π} h => ⟨h.1.1, ?_⟩, inst := fun {i} h => ?_, table := hT }
  · rintro ⟨o, h1, h2⟩
    exact ⟨o, (Late.mayOut_whole _).mp h1, h2⟩
  · rintro ⟨o, h1, h2⟩
    exact ⟨o, (Late.mayOut_whole _).mpr h1, h2⟩
  · exact (Late.madeF_of_hold h.2).toIr (fun _ h => h) (fun _ h => h) rfl (fun _ h => h.1) hlist
      fun _ _ ⟨o, h1, h2⟩ => ⟨o, (Late.mayOut_whole _).mp h1, h2⟩
  · exact h.toIr (fun _ h => h) (fun _ h => h) rfl (fun _ h => h.1) hlist
      fun _ _ ⟨o, h1, h2⟩ => ⟨o, (Late.mayOut_whole _).mp h1, h2⟩

/-- The table of the requests that widen a request holds nothing. -/
theorem wide_table : Late.MadeTable (wide c) c.ann S := ⟨fun h => h.elim, fun h => h.elim⟩

end Lemma.Size
