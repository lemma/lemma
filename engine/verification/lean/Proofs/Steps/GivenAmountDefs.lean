module
public import Proofs.Steps.GivenAmountNarrow
public import Proofs.Steps.GrowSite
public import Proofs.Steps.GrowSize
public import Proofs.Steps.GrowSupplied

/-! Package F2-C2: what the proof of `reads_amount` fixes and keeps (the data of the call, the
hypotheses about the functions it calls), the reading of one factor (`ReadW`), the invariant of the
loop over the factors (`AmState`) and what the loop and the rest of the rule must give (`AmSound`,
`AmCompl`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The data of a call of `reads_amount`: the context, the heap, the amount and what it is read
for. -/
structure AmIn where
  ctx : eval.context.Ctx
  heap0 : eval.heap.Heap
  c : Ctx
  L : Limits
  memo : eval.outcome.Memo
  es : List Entry
  s : eval.given.Sup
  Φ : Frame
  I : Instance
  l : Nat
  Tm : Ty
  n : math.rationals.Rational
  fs : Slice eval.request.ReqFactor
  nq : ℚ
  fl : List (Key × Nat × Nat × Int)
  M' : Meas

namespace AmIn

abbrev nodes (A : AmIn) : List ir.program.Node := A.ctx.program.exprs.nodes.val

noncomputable abbrev M (A : AmIn) : Memo := Memo.ofEntries A.es

/-- The violation that an amount raises for a path that no request can make. -/
noncomputable abbrev w (A : AmIn) : Outcome := A.c.raise A.Φ (.shape A.Tm)

abbrev ks (A : AmIn) : List Key := A.fl.map (·.1)

abbrev names (A : AmIn) : List (Nat × Nat) := A.fl.map fun f => (f.2.1, f.2.2.1)

abbrev exps (A : AmIn) : List Int := A.fl.map fun f => f.2.2.2

abbrev cost (A : AmIn) : Nat := (ReqVal.amount A.nq A.fl).cost

/-- The operation of the strict operator of the amount. -/
noncomputable abbrev sup (A : AmIn) : List Value → Option Outcome :=
  fun vs => suppliedOut A.c A.Φ A.names A.nq A.exps (A.c.prog.factorsDim A.fl)
    (vs.drop A.fl.length)

/-- At most this many cells are added for the first `i` factors: three for each part of the key
and three more. -/
def growth (A : AmIn) (i : Nat) : Nat := ((A.fl.take i).map fun f => 3 * f.1.length + 3).sum

/-- The cost of the factors. -/
def fsum (A : AmIn) : Nat := (A.fl.map fun f => 8 * (f.1.length + 3)).sum

/-- The objects that reading the paths of the factors may intern (`factorObjs`), and the raise of
`shape` for a path that no request can make. -/
noncomputable def objs (A : AmIn) : List RoomLedger.SObj :=
  (A.fl.flatMap fun f => RoomCount.factorObjs A.c f.1) ++ raiseObjs A.c A.Φ (.shape A.Tm)

/-- The raises of `withinExactLimit` that the product of the sizes may give (`supplied_out`). -/
noncomputable def exactObjs (A : AmIn) : List RoomLedger.SObj :=
  raiseObjs A.c A.Φ (.withinExactLimit .mul) ++ raiseObjs A.c A.Φ (.withinExactLimit .pow)

end AmIn

/-- The object of an outcome: its value, or its violation. -/
def voObjs : Outcome → List RoomLedger.SObj
  | .val v => [.val v]
  | .violation S _ => [.srcs S]

/-- What a call of `reads_amount` starts from. -/
structure AmOk (A : AmIn) : Prop where
  hE : StepEnvCore A.ctx A.heap0 A.c A.L A.memo A.es
  hPd : PendingOk A.c (Memo.ofEntries A.es)
  hsz : SizeNodes A.ctx A.c
  hS : SupRep A.nodes A.heap0 A.s A.Φ A.I A.l A.Tm
  hn : Rational.Valid A.n
  hq : Rational.toQ A.n = A.nq
  hF : List.Forall₂ (ReqFactorRep A.heap0) A.fs.val A.fl
  hShape : Shape A.c A.I.definition A.l (.elem (.measure A.M')) (.amount A.nq A.fl)
  hNamed : A.M'.Named
  hcost : (ReqVal.amount A.nq A.fl).cost + 64 ≤ 2 ^ 32
  room : A.heap0.cells.val.length + A.cost + 8 < Usize.max
  hcs : CellsSmall A.heap0

/-- What the proof takes from the functions that `reads_amount` calls. -/
structure AmHyps : Prop where
  classify : Helper.classify
  pathRead : Helper.pathRead
  classifyGrow : GvClassifyGrow
  pathReadGrow : GvPathReadGrow
  sizePlaces : GvSizePlaces
  supplied : GvSuppliedOut
  factorsDim : GvFactorsDim
  raise : GvRaise
  sizeSmall : GvSizeSmall

/-! ## Arithmetic of the cost -/

theorem AmIn.cost_eq (A : AmIn) : A.cost = 16 + A.fsum := by
  simp [AmIn.cost, AmIn.fsum, ReqVal.cost]

theorem AmIn.growth_succ (A : AmIn) {i : Nat} (hi : i < A.fl.length) :
    A.growth (i + 1) = A.growth i + (3 * (A.fl[i]'hi).1.length + 3) := by
  simp only [AmIn.growth]
  rw [← List.take_append_getElem hi, List.map_append, List.sum_append]
  simp

theorem AmIn.growth_zero (A : AmIn) : A.growth 0 = 0 := by simp [AmIn.growth]

theorem ga_sum_split (fl : List (Key × Nat × Nat × Int)) (h : (Key × Nat × Nat × Int) → Nat)
    (i : Nat) : (fl.map h).sum = ((fl.take i).map h).sum + ((fl.drop i).map h).sum := by
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

theorem ga_sum_take_le (fl : List (Key × Nat × Nat × Int)) (g h : (Key × Nat × Nat × Int) → Nat)
    (hgh : ∀ f ∈ fl, g f ≤ h f) (i : Nat) :
    ((fl.take i).map g).sum ≤ ((fl.map h).sum) := by
  have h1 : ((fl.take i).map g).sum ≤ ((fl.take i).map h).sum :=
    List.sum_le_sum (fun f hf => hgh f (List.mem_of_mem_take hf))
  have h2 := ga_sum_split fl h i
  omega

/-- The room for the factor `i` after the cells that the factors before it added. -/
theorem AmIn.room_at (A : AmIn) {i : Nat} (hi : i < A.fl.length) :
    A.growth i + 8 * ((A.fl[i]'hi).1.length + 3) ≤ A.fsum := by
  have hs := ga_sum_split A.fl (fun f => 8 * (f.1.length + 3)) i
  have hd : (A.fl.drop i) = (A.fl[i]'hi) :: A.fl.drop (i + 1) := List.drop_eq_getElem_cons hi
  have h1 : A.growth i ≤ ((A.fl.take i).map fun f => 8 * (f.1.length + 3)).sum := by
    simp only [AmIn.growth]
    exact List.sum_le_sum (fun f _ => by omega)
  have h3 : 8 * ((A.fl[i]'hi).1.length + 3) ≤
      ((A.fl.drop i).map fun f => 8 * (f.1.length + 3)).sum := by
    rw [hd, List.map_cons, List.sum_cons]
    omega
  simp only [AmIn.fsum]
  omega

theorem AmIn.growth_le (A : AmIn) (i : Nat) : A.growth i ≤ A.fsum := by
  simp only [AmIn.growth, AmIn.fsum]
  apply ga_sum_take_le
  intro f _
  omega

theorem AmIn.length_le_fsum (A : AmIn) : A.fl.length ≤ A.fsum := by
  simp only [AmIn.fsum]
  induction A.fl with
  | nil => simp
  | cons f fl ih => simp; omega

theorem ga_keys_aux (fl : List (Key × Nat × Nat × Int)) :
    (fl.map fun f => f.1.length).sum + 2 * fl.length ≤ (fl.map fun f => 8 * (f.1.length + 3)).sum := by
  induction fl with
  | nil => simp
  | cons f fl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem AmIn.keys_le_fsum (A : AmIn) :
    (A.fl.map fun f => f.1.length).sum + 2 * A.fl.length ≤ A.fsum := ga_keys_aux _

end Lemma.Link

namespace Lemma.Ir

open Lemma.Link

/-! ## The reading of one factor -/

/-- What the path of a factor gives, with the places read: what `PathRead` says of a path that the
request makes or may make, and the violation `w` of the amount, with no place, of one that it cannot
make. -/
def ReadW (c : Ctx) (M : Memo) (w : Outcome) (q : Key) (o : Outcome) (rs : List Place) : Prop :=
  ((c.PathMade q ∨ c.PathPending q) ∧ PathRead c M q o rs) ∨
    (¬ (c.PathMade q ∨ c.PathPending q) ∧ o = w ∧ rs = [])

theorem ReadW.in_memo {c : Ctx} {M : Memo} {w : Outcome} {q : Key} {o : Outcome}
    {rs : List Place} (h : ReadW c M w q o rs) : ∀ r ∈ rs, M r ≠ none := by
  rcases h with ⟨_, h⟩ | ⟨_, _, rfl⟩
  · exact h.in_memo
  · simp

theorem ReadW.length_le {c : Ctx} {M : Memo} {w : Outcome} {q : Key} {o : Outcome}
    {rs : List Place} (h : ReadW c M w q o rs) : rs.length ≤ q.length := by
  rcases h with ⟨_, h⟩ | ⟨_, _, rfl⟩
  · exact h.length_le
  · simp

theorem PathsReadW.snoc {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key} {os : List Outcome}
    {rr : List Place} (h : PathsReadW c M w ks os rr) {q : Key} {o : Outcome} {r : List Place}
    (hr : ReadW c M w q o r) : PathsReadW c M w (ks ++ [q]) (os ++ [o]) (rr ++ r) := by
  rcases hr with ⟨hok, hp⟩ | ⟨hw, rfl, rfl⟩
  · exact h.snoc_read hok hp
  · simpa using h.snoc_wrong hw

theorem PathsReadW.cons_inv {c : Ctx} {M : Memo} {w : Outcome} {q : Key} {rest : List Key}
    {os : List Outcome} {rr : List Place} (h : PathsReadW c M w (q :: rest) os rr) :
    ∃ o r os' rr', os = o :: os' ∧ rr = r ++ rr' ∧ ReadW c M w q o r ∧
      PathsReadW c M w rest os' rr' := by
  cases h with
  | read hok h hr => exact ⟨_, _, _, _, rfl, rfl, Or.inl ⟨hok, h⟩, hr⟩
  | wrong hw hr => exact ⟨_, _, _, _, rfl, by simp, Or.inr ⟨hw, rfl, rfl⟩, hr⟩

theorem PathsReadW.reads_le {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key} {os : List Outcome}
    {rr : List Place} (h : PathsReadW c M w ks os rr) : rr.length ≤ (ks.map List.length).sum := by
  induction h with
  | nil => simp
  | read hok h hr ih =>
    have := h.length_le
    simp; omega
  | wrong hw hr ih => simp; omega

end Lemma.Ir

namespace Lemma.Link

open Lemma.Ir

theorem ga_growth_aux (fl : List (Key × Nat × Nat × Int)) :
    (fl.map fun f => 3 * f.1.length + 3).sum + fl.length ≤
      (fl.map fun f => 8 * (f.1.length + 3)).sum := by
  induction fl with
  | nil => simp
  | cons f fl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem AmIn.growth_len_le (A : AmIn) : A.growth A.fl.length + A.fl.length ≤ A.fsum := by
  simp only [AmIn.growth, AmIn.fsum, List.take_length]
  exact ga_growth_aux _

theorem ga_sizePlaces_length (names : List (Nat × Nat)) (os : List Outcome) :
    (sizePlaces names os).length ≤ names.length := by
  unfold sizePlaces
  calc _ ≤ (names.zip os).length := List.length_filterMap_le _ _
    _ ≤ names.length := by simp

theorem ga_f2_get {α β : Type} {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) {i : Nat} (hi : i < a.length) :
    ∃ x y, a[i]? = some x ∧ b[i]? = some y ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons x y _ _ hxy _ ih =>
    cases i with
    | zero => exact ⟨x, y, rfl, rfl, hxy⟩
    | succ j =>
      obtain ⟨x', y', h1, h2, h3⟩ := ih (by simpa using hi)
      exact ⟨x', y', by simpa using h1, by simpa using h2, h3⟩

end Lemma.Link
