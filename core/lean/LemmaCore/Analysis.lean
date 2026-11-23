module

public import LemmaCore.Eval

/-!
# Demanded set, open keys, asked keys and change points

Transcribes `CORE.md`:
- 10.1: the demanded set `demanded(Φ, e)`;
- 10.2: the analyzed occurrences `analyzed(Φ, e)`; the open keys `open(Φ, e)` and the asked
  keys `ask(Φ, e)` of an analysis (their combinators are in `LemmaCore.Eval`, as the result
  of `eval` is the analysis);
- 10.3: the analysis of every term is the result of `eval` (`LemmaCore.Eval`);
- 10.4: the request at another instant, reads of the root instant, boundary occurrences
  and their boundaries, continuous entries, swept occurrences and values, refusal, and the
  sweep over a period.
-/

@[expose] public section
namespace LemmaCore

variable {C : Carrier}

/-! ## Occurrences (`CORE.md` 10.1, 10.2) -/

/-- An occurrence with its result: a frame, a term, and the result of evaluating the term
in the frame, which holds its outcome (`CORE.md` 10.1). -/
structure Occ (C : Carrier) where
  Φ : Frame C
  e : Term C
  res : Res C

/-- The outcome attached to an occurrence. -/
def Occ.out (o : Occ C) : Outcome C := o.res.ana.out

mutual
  /-- `analyzed(Φ, e)` of a result (`CORE.md` 10.2): the occurrence `(Φ, e)` with its
  outcome, followed by `analyzed` of each occurrence its rule reads, in order. -/
  def Res.analyzed (Φ : Frame C) (e : Term C) : Res C → List (Occ C)
    | .mk a rs => ⟨Φ, e, .mk a rs⟩ :: Entry.analyzedList rs

  def Entry.analyzedList : List (Entry C) → List (Occ C)
    | [] => []
    | .mk _ Φ e nd :: rs => nd.analyzed Φ e ++ Entry.analyzedList rs
end

mutual
  /-- `demanded(Φ, e)` of a result (`CORE.md` 10.1): the occurrence `(Φ, e)` followed by the
  demanded sets of the occurrences its construct demands, in order. -/
  def Res.demanded (Φ : Frame C) (e : Term C) : Res C → List (Occ C)
    | .mk a rs => ⟨Φ, e, .mk a rs⟩ :: Entry.demandedList rs

  def Entry.demandedList : List (Entry C) → List (Occ C)
    | [] => []
    | .mk d Φ e nd :: rs => (if d then nd.demanded Φ e else []) ++ Entry.demandedList rs
end

section
variable (pr : Prim C) (P : Program C) (σ : Request C)

/-- `analyzed(Φ, e)` at fuel `n` (`CORE.md` 10.2). -/
def analyzed (n : Nat) (Φ : Frame C) (e : Term C) : Ev (List (Occ C)) :=
  (fun nd => nd.analyzed Φ e) <$> eval pr P σ n Φ e

/-- `demanded(Φ, e)` at fuel `n` (`CORE.md` 10.1). -/
def demanded (n : Nat) (Φ : Frame C) (e : Term C) : Ev (List (Occ C)) :=
  (fun nd => nd.demanded Φ e) <$> eval pr P σ n Φ e

/-- The open keys `open(Φ, e)` at fuel `n` (`CORE.md` 10.2). -/
def openKeys (n : Nat) (Φ : Frame C) (e : Term C) : Ev (List Key) :=
  (fun nd => nd.ana.K) <$> eval pr P σ n Φ e

/-- The asked keys `ask(Φ, e)` at fuel `n` (`CORE.md` 10.2). -/
def askedKeys (n : Nat) (Φ : Frame C) (e : Term C) : Ev (List Key) :=
  (fun nd => nd.ana.A) <$> eval pr P σ n Φ e

end

/-! ## Change points (`CORE.md` 10.4) -/

/-- `σ[s]`: `σ` with instant `s` (`CORE.md` 10.4). -/
def Request.at (σ : Request C) (s : C.Date) : Request C := { σ with instant := s }

/-- An occurrence reads the root instant: its term is `?now` or `?effective`, and the
nearest binding of that implicit in its frame is `root` (`CORE.md` 10.4). -/
def readsRoot (P : Program C) (Φ : Frame C) : Term C → Bool
  | .implicit g =>
      (g == P.now || g == P.effective) &&
        (match Φ.implicit? g with
         | some .root => true
         | _ => false)
  | _ => false

/-- An occurrence is instant-independent: no entry of its analyzed sequence reads the root
instant (`CORE.md` 10.4). -/
def Res.independent (P : Program C) (Φ : Frame C) (e : Term C) (nd : Res C) : Bool :=
  (nd.analyzed Φ e).all (fun o => !readsRoot P o.Φ o.e)

/-- The comparison operators of a boundary occurrence (`CORE.md` 10.4). -/
def cmpOps : List Op := [.lt, .le, .gt, .ge, .is]

/-- When the occurrence of `e` whose rule reads the entries `rs` is a boundary occurrence,
the position (`0` or `1`) of its operand `a`, which reads the root instant while the other
operand is instant-independent (`CORE.md` 10.4): a comparison
`prim(op, [a, e'], plain)` or `prim(op, [e', a], plain)` with `op ∈ { lt, le, gt, ge, is }`,
or a membership `member(a, e')`. The entries of a strict operator with two operands are its
two operand occurrences, in order. -/
def boundaryA? (P : Program C) (e : Term C) (rs : List (Entry C)) : Option Nat :=
  match e, rs with
  | .prim op [_, _] .plain, [.mk _ Φ₁ e₁ n₁, .mk _ Φ₂ e₂ n₂] =>
      if cmpOps.contains op then
        if readsRoot P Φ₁ e₁ && n₂.independent P Φ₂ e₂ then some 0
        else if readsRoot P Φ₂ e₂ && n₁.independent P Φ₁ e₁ then some 1
        else none
      else none
  | .member _ _, [.mk _ Φ₁ e₁ _, .mk _ Φ₂ e₂ n₂] =>
      if readsRoot P Φ₁ e₁ && n₂.independent P Φ₂ e₂ then some 0 else none
  | _, _ => none

/-- `d⁺`, the instant of `d` plus one microsecond: `shift_duration(d, 1/1000000)`, in the
offset of `d` (`CORE.md` 8.4, 10.4); none when it is not a representable date. -/
def plusMicro (pr : Prim C) (d : C.Date) : List C.Date :=
  match pr.apply .shiftDuration [.date d, .num (1 / 1000000)] with
  | .val (.date d') => [d']
  | _ => []

/-- A date `b` at or after `s`, as the instant of `b` expressed in the offset of `s`, the
request's offset: `s` moved by the seconds from `s` to `b` (`CORE.md` 8.4, 10.4). None for
a date before `s`, which is no boundary greater than `s`, and for an instant that the
offset of `s` cannot express, which is after every date in that offset. -/
def inOffsetOf (pr : Prim C) (s b : C.Date) : List C.Date :=
  match pr.compare (.date s) (.date b) with
  | some .lt | some .eq =>
      match pr.apply .spanDuration [.range (.date s) (.date b)] with
      | .val (.num n) =>
          match pr.apply .shiftDuration [.date s, .num n] with
          | .val (.date b') => [b']
          | _ => []
      | _ => []
  | _ => []

/-- The boundaries of a boundary occurrence at the sweep instant `s` (`CORE.md` 10.4), in
the offset of `s`. For a comparison whose other operand `e'` has outcome `val(date(d))`,
with `d` and `d⁺` the instant of `d` and that instant plus one microsecond: with `a` on the
left, `d` for `ge` and `lt`, `d⁺` for `gt` and `le`; with `a` on the right, `d⁺` for `ge`
and `lt`, `d` for `gt` and `le`; `d` and `d⁺` for `is`. For a membership whose `e'` has
outcome `val(range(lo, hi))`: `lo` and `hi`. When `e'` vetoes there are none. A date before
`s` gives none: its comparison has one outcome at every instant from `s` on. -/
def ownBoundaries (pr : Prim C) (P : Program C) (s : C.Date) (e : Term C)
    (rs : List (Entry C)) : List C.Date :=
  match boundaryA? P e rs, e, rs with
  | some side, .prim op _ _, [en₁, en₂] =>
      match (if side = 0 then en₂ else en₁).node.ana.out with
      | .val (.date d) =>
          let ds := inOffsetOf pr s d
          if op == .is then ds ++ ds.flatMap (plusMicro pr)
          else if (op == .ge || op == .lt) == (side == 0) then ds
          else ds.flatMap (plusMicro pr)
      | _ => []
  | some _, .member _ _, [_, en₂] =>
      match en₂.node.ana.out with
      | .val (.range (.date lo) (.date hi)) => inOffsetOf pr s lo ++ inOffsetOf pr s hi
      | _ => []
  | _, _, _ => []

mutual
  /-- The boundaries at the sweep instant `s` of every boundary occurrence in an analyzed
  sequence (`CORE.md` 10.4). -/
  def Res.boundaries (pr : Prim C) (P : Program C) (s : C.Date) (e : Term C) :
      Res C → List C.Date
    | .mk _ rs => ownBoundaries pr P s e rs ++ Entry.boundariesList pr P s rs

  def Entry.boundariesList (pr : Prim C) (P : Program C) (s : C.Date) :
      List (Entry C) → List C.Date
    | [] => []
    | .mk _ _ e nd :: rs => nd.boundaries pr P s e ++ Entry.boundariesList pr P s rs
end

mutual
  /-- Some entry of an analyzed sequence is continuous (`CORE.md` 10.4): it reads the root
  instant and is not the operand `a` of its parent boundary occurrence. `asA` says that the
  entry `(Φ, e)` is that operand. -/
  def Res.continuous (P : Program C) (asA : Bool) (Φ : Frame C) (e : Term C) : Res C → Bool
    | .mk _ rs => (readsRoot P Φ e && !asA) || Entry.continuousList P (boundaryA? P e rs) 0 rs

  def Entry.continuousList (P : Program C) (aIdx : Option Nat) : Nat → List (Entry C) → Bool
    | _, [] => false
    | i, .mk _ Φ e nd :: rs =>
        nd.continuous P (aIdx == some i) Φ e || Entry.continuousList P aIdx (i + 1) rs
end

section
variable (pr : Prim C) (P : Program C)

mutual
  /-- The swept occurrences under `σ` (`CORE.md` 10.4): the least set that contains the root
  occurrences (7.13) and, for every swept value, each element thunk of a list that is a
  term in a frame, and the read of each field of an instance in its instance frame. -/
  inductive Swept (σ : Request C) : Frame C → Term C → Prop where
    | root {d : Def C} {r : Result C} :
        P.def? σ.root = some d → r ∈ d.results → Swept σ ((rootInst P σ).frame d) r.body
    | elem {ℓs : List (Thunk C)} {e : Term C} {Φ : Frame C} :
        SweptValue σ (.list ℓs) → Thunk.term e Φ ∈ ℓs → Swept σ Φ e
    | field {i : Inst C} {d : Def C} {l : Label} {t : Term C} :
        SweptValue σ (.inst i) → P.def? i.def_ = some d → l ∈ d.labels →
        d.fieldTerm? l = some t → Swept σ (i.frame d) t

  /-- A swept value (`CORE.md` 10.4): the value of a swept occurrence, or a ready element
  thunk of a swept value. -/
  inductive SweptValue (σ : Request C) : Value C → Prop where
    | occ {Φ : Frame C} {e : Term C} {v : Value C} :
        Swept σ Φ e → Evals pr P σ Φ e (.val v) → SweptValue σ v
    | ready {ℓs : List (Thunk C)} {v : Value C} :
        SweptValue σ (.list ℓs) → Thunk.ready v ∈ ℓs → SweptValue σ v
end

/-- `a` is before `b` as instants. -/
def DLt (a b : C.Date) : Prop := pr.compare (.date a) (.date b) = some .lt

/-- The segmentation at `s` is refused: an entry of the analyzed sequence of a swept
occurrence under `σ[s]` is continuous (`CORE.md` 10.4). -/
def Refused (σ : Request C) (s : C.Date) : Prop :=
  ∃ Φ e n nd, Swept pr P (σ.at s) Φ e ∧ eval pr P (σ.at s) n Φ e = .ok nd ∧
    nd.continuous P false Φ e = true

/-- `b` is a boundary of a boundary occurrence in the analyzed sequence of a swept
occurrence under `σ[s]` (`CORE.md` 10.4). -/
def IsBoundary (σ : Request C) (s b : C.Date) : Prop :=
  ∃ Φ e n nd, Swept pr P (σ.at s) Φ e ∧ eval pr P (σ.at s) n Φ e = .ok nd ∧
    b ∈ nd.boundaries pr P s e

/-- `b` is the earliest boundary greater than `s` (`CORE.md` 10.4). -/
def Earliest (σ : Request C) (s b : C.Date) : Prop :=
  IsBoundary pr P σ s b ∧ DLt pr s b ∧
    ∀ b', IsBoundary pr P σ s b' → DLt pr s b' → ¬ DLt pr b' b

/-- The end `s'` of the segment from `s` in a period ending at `t₁` (`CORE.md` 10.4): the
earliest boundary greater than `s`, which is in the request's offset, or `t₁` when there is
none or when it is after `t₁`. -/
def SegmentEnd (σ : Request C) (s t₁ s' : C.Date) : Prop :=
  (∃ b, Earliest pr P σ s b ∧ ¬ DLt pr t₁ b ∧ s' = b) ∨
  (((¬ ∃ b, Earliest pr P σ s b) ∨ ∃ b, Earliest pr P σ s b ∧ DLt pr t₁ b) ∧ s' = t₁)

/-- The sweep from `s` to `t₁` (`CORE.md` 10.4): the segments `[s, s')` in order, or `none`
when the segmentation is refused. The sweep over `[t₀, t₁)` is `Sweep σ t₁ t₀`. -/
inductive Sweep (σ : Request C) (t₁ : C.Date) : C.Date → Option (List (C.Date × C.Date)) → Prop where
  | done {s : C.Date} : ¬ DLt pr s t₁ → Sweep σ t₁ s (some [])
  | refused {s : C.Date} : DLt pr s t₁ → Refused pr P σ s → Sweep σ t₁ s none
  | step {s s' : C.Date} {r : Option (List (C.Date × C.Date))} :
      DLt pr s t₁ → ¬ Refused pr P σ s → SegmentEnd pr P σ s t₁ s' → Sweep σ t₁ s' r →
      Sweep σ t₁ s (r.map ((s, s') :: ·))

end

end LemmaCore
