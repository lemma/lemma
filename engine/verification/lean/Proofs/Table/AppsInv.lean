module
public import Proofs.Table.Build
public import Proofs.Encode.IntakeStack
public import Proofs.Bytes.TableSlots

/-! What the search for the applications of the definitions (`ApplicationSearch` of
`eval/context.rs`) keeps: the marks of the nodes that the walks of a definition reached
(`Stamped`), the keys of the definitions it searched (`KeyFinal`, as `ApplicationsRep` says) and
of the definition it searches (`KeyPartial`), and the counts that bound its tables and its stack
(`stampW`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec

/-! ## Reaching nodes -/

/-- A node reaches the parts outside bodies of every node it reaches. -/
theorem ReachesOutside.tail {nodes : List ir.program.Node} {i k j : Nat} {n : ir.program.Node}
    (h : ReachesOutside nodes i k) (hk : nodes[k]? = some n) (hj : j ∈ partsOutside n) :
    ReachesOutside nodes i j := by
  induction h with
  | refl i => exact .step hk hj (.refl j)
  | step h' hj' _ ih => exact .step h' hj' (ih hk)

/-- Some root of `R` reaches the node. -/
def Reached (nodes : List ir.program.Node) (R : List (Option Usize × Usize)) (e : Nat) : Prop :=
  ∃ r ∈ R, ReachesOutside nodes r.2.val e

/-- The node `e` is an application with the name `n`. -/
def IsAppNamed (nodes : List ir.program.Node) (n e : Nat) : Prop :=
  ∃ (f n' : Usize) (args : alloc.vec.Vec ir.program.Argument),
    nodes[e]? = some (.Apply f n' args) ∧ n'.val = n

theorem applicationFrom_iff {nodes : List ir.program.Node} {n root e : Nat} :
    ApplicationFrom nodes n root e ↔ ReachesOutside nodes root e ∧ IsAppNamed nodes n e :=
  Iff.rfl

/-- The name of a node that is an application. -/
def appName : ir.program.Node → Option Usize
  | .Apply _ n _ => some n
  | _ => none

theorem isAppNamed_iff {nodes : List ir.program.Node} {n e : Nat} {nd : ir.program.Node}
    (h : nodes[e]? = some nd) : IsAppNamed nodes n e ↔ (appName nd).map (·.val) = some n := by
  constructor
  · rintro ⟨f, n', args, h', hn⟩
    rw [h] at h'
    cases h'
    simp [appName, hn]
  · intro hn
    cases nd with
    | Apply f n' args => exact ⟨f, n', args, h, by simpa [appName] using hn⟩
    | _ => simp [appName] at hn

/-! ## Marks -/

/-- The mark of the node `e` is `st`. -/
def Stamped (seen : List Usize) (st e : Nat) : Prop := seen[e]?.map (·.val) = some st

instance (seen : List Usize) (st e : Nat) : Decidable (Stamped seen st e) :=
  inferInstanceAs (Decidable (_ = _))

/-- The sum of the weights of the marked nodes. -/
def stampW (seen : List Usize) (st : Nat) (w : Nat → Nat) : Nat :=
  ((List.range seen.length).map fun e => if Stamped seen st e then w e else 0).sum

theorem sum_range_update (n e c : Nat) (f g : Nat → Nat) (he : e < n)
    (hg : ∀ i, i ≠ e → g i = f i) (hge : g e = f e + c) :
    ((List.range n).map g).sum = ((List.range n).map f).sum + c := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
    · rw [ih he]
      simp [hg n (by omega)]
      omega
    · have : (List.range e).map g = (List.range e).map f :=
        List.map_congr_left fun i hi => hg i (by simp at hi; omega)
      rw [this]
      simp [hge]
      omega

theorem stampW_le (seen : List Usize) (st : Nat) (w : Nat → Nat) :
    stampW seen st w ≤ ((List.range seen.length).map w).sum := by
  unfold stampW
  apply List.sum_le_sum
  intro i _
  split <;> omega

/-- Marking a node that has another mark adds its weight. -/
theorem stampW_set (seen : List Usize) (st : Nat) (w : Nat → Nat) {e : Nat}
    (he : e < seen.length) (hn : ¬ Stamped seen st e) (x : Usize) (hx : x.val = st) :
    stampW (seen.set e x) st w = stampW seen st w + w e := by
  unfold stampW
  rw [List.length_set]
  apply sum_range_update _ e (w e) _ _ he
  · intro i hi
    have : Stamped (seen.set e x) st i ↔ Stamped seen st i := by
      unfold Stamped
      rw [List.getElem?_set_ne (Ne.symm hi)]
    simp only [this]
  · have h1 : Stamped (seen.set e x) st e := by
      simp [Stamped, List.getElem?_set_self he, hx]
    simp [h1, hn]

theorem stampW_mono (seen : List Usize) (st : Nat) (w : Nat → Nat) (e : Nat) (he : e < seen.length)
    (hs : Stamped seen st e) : w e ≤ stampW seen st w := by
  unfold stampW
  have hm : e ∈ List.range seen.length := List.mem_range.mpr he
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun e =>
    if Stamped seen st e then w e else 0) hm)
  simpa [hs] using this

/-- No node has a mark above every mark. -/
theorem stampW_zero (seen : List Usize) (st : Nat) (w : Nat → Nat)
    (h : ∀ (e : Nat) (x : Usize), seen[e]? = some x → x.val < st) : stampW seen st w = 0 := by
  unfold stampW
  apply List.sum_eq_zero
  intro y hy
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨e, he, rfl⟩ := hy
  have : ¬ Stamped seen st e := by
    simp only [Stamped, List.getElem?_eq_getElem he, Option.map_some, Option.some.injEq]
    have := h e _ (List.getElem?_eq_getElem he)
    omega
  simp [this]

/-- The number of the parts outside bodies of the node `e`. -/
def partsW (nodes : List ir.program.Node) (e : Nat) : Nat :=
  ((nodes[e]?).map fun n => (partsOutside n).length).getD 0

theorem sum_partsW (nodes : List ir.program.Node) :
    ((List.range nodes.length).map (partsW nodes)).sum =
      (nodes.map fun n => (partsOutside n).length).sum := by
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < nodes.length := by simpa using h2
  simp [partsW, List.getElem?_eq_getElem hi]

theorem sum_one (n : Nat) : ((List.range n).map fun _ => 1).sum = n := by
  simp

/-! ## The keys of the table of applications -/

/-- No root of `R` before the position `i` reaches an application with the name `n`. -/
def NoEarlier (nodes : List ir.program.Node) (R : List (Option Usize × Usize)) (n i : Nat) : Prop :=
  ∀ (j : Nat) (r' : Option Usize × Usize), j < i → R[j]? = some r' →
    ∀ e, ¬ ApplicationFrom nodes n r'.2.val e

/-- The key `(a, n, c)` of the table of applications of a definition that the search has searched,
as `ApplicationsRep` says. -/
def KeyFinal (rp : ir.program.Program) (kt : eval.table.KeyTable)
    (apps : List eval.context.Application) (a n c : Nat) : Prop :=
  match keyGet kt a n c with
  | some k => c = 0 ∧ ∃ (D : ir.program.Definition) (ap : eval.context.Application) (i : Nat)
      (r : Option Usize × Usize), rp.definitions.val[a]? = some D ∧
      apps[k]? = some ap ∧ (defRoots D)[i]? = some r ∧ ap.owner = r.1 ∧
      ApplicationFrom rp.exprs.nodes.val n r.2.val ap.expr.val ∧
      (∀ (j : Nat) (r' : Option Usize × Usize), j < i → (defRoots D)[j]? = some r' →
        ∀ e, ¬ ApplicationFrom rp.exprs.nodes.val n r'.2.val e) ∧
      (outsideOrder rp.exprs.nodes.val r.2.val).find? (isApplicationNamed rp.exprs.nodes.val n) =
        some ap.expr.val
  | none => c = 0 → ∀ D, rp.definitions.val[a]? = some D → ∀ r ∈ defRoots D,
      ∀ e, ¬ ApplicationFrom rp.exprs.nodes.val n r.2.val e

/-- The key `(d, n, 0)` of the definition `d` whose roots are `R`, after the walks from the roots
before the position `k`: the application of the first root that reaches one, the first in the order
of the search from that root, or no marked node is an application with the name. -/
def KeyPartial (nodes : List ir.program.Node) (R : List (Option Usize × Usize)) (k : Nat)
    (kt : eval.table.KeyTable) (apps : List eval.context.Application) (seen : List Usize)
    (d n : Nat) : Prop :=
  match keyGet kt d n 0 with
  | some k' => ∃ (ap : eval.context.Application) (i : Nat) (r : Option Usize × Usize),
      apps[k']? = some ap ∧ i < k ∧ R[i]? = some r ∧ ap.owner = r.1 ∧
      ApplicationFrom nodes n r.2.val ap.expr.val ∧ NoEarlier nodes R n i ∧
      (outsideOrder nodes r.2.val).find? (isApplicationNamed nodes n) = some ap.expr.val
  | none => ∀ e, Stamped seen (d + 1) e → ¬ IsAppNamed nodes n e

/-- The table of applications and the applications, while the search is at the definition `d`
whose roots are `R`, after the walks from the roots before `k`; the table, built by inserts alone
from `KeyTable::new`, has at most `max 16 (4 * entries)` slots. -/
def TabInv (rp : ir.program.Program) (d : Nat) (R : List (Option Usize × Usize)) (k : Nat)
    (kt : eval.table.KeyTable) (apps : List eval.context.Application) (seen : List Usize) :
    Prop :=
  WfKeyTable kt ∧ apps.length = kt.entries.val.length ∧
  kt.slots.val.length ≤ max 16 (4 * kt.entries.val.length) ∧
  (∀ a n c, a < d → KeyFinal rp kt apps a n c) ∧
  (∀ a n c, d < a → keyGet kt a n c = none) ∧
  (∀ n c, c ≠ 0 → keyGet kt d n c = none) ∧
  ∀ n, KeyPartial rp.exprs.nodes.val R k kt apps seen d n

end Lemma.Link.TableSpec
