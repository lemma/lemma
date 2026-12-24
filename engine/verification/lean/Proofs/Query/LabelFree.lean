module
public import Specification.Ir.LabelFree
public import Proofs.Query.InspectionTree
public import Proofs.Query.WidePass

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π ρ : Place} {k : Key} {l : Nat}
  {guards : Set Place} {es ts : List Entry} {e f : Entry}

theorem Key.Matches.last_label {p : Key} (hit : Key.Matches (p ++ [.label l]) k) :
    k.getLast? = some (.label l) := by
  obtain ⟨a,b,rfl,_,tail⟩ := Ren.matches_append hit
  cases tail with
  | cons h hs =>
    cases Ren.seg_label h
    cases hs
    simp

theorem Key.Matches.root_status {p : Key} (hit : Key.Matches (p ++ [.label l]) k) :
    p.isEmpty = k.tail.isEmpty := by
  have len := List.Forall₂.length_eq hit
  simp only [List.length_append,List.length_singleton] at len
  rw [Bool.eq_iff_iff]
  simp only [List.isEmpty_iff_length_eq_zero, List.length_tail]
  omega

theorem LabelFree.read {field : Nat × Bool} (free : LabelFree c.prog field π) (edge : MayRead' (c.widening A) π ρ) :
    LabelFree c.prog field ρ := by
  cases free
  case input d m f ty _ => exact (scalar_input_leaf f d m ty edge).elim
  case' «name» d m child => have named := m; have defn := d; have next := child
  case' inspect child => have next := child
  case' prim children => have args := children
  case' stated children => have args := children
  all_goals
    cases edge with
    | step step _ mem =>
      cases step with
      | keys eq => simp at eq
      | step s =>
        cases s
        first
        | cases mem
          done
        | obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
          exact args a ha
        | cases List.mem_singleton.mp mem
          exact next
        | rename_i d hm defined lookup
          change c.prog.definitions[_]? = _ at d
          rw [defn] at d
          cases d
          rw [named] at hm
          cases hm
          cases List.mem_singleton.mp mem
          exact next
    | listOf h | body h => simp [Expr.bodyOp?] at h
    | pick h => simp [Expr.picksFrom?] at h
    | keyElem h | keyPlace h => simp at h

theorem LabelFree.absent (free : LabelFree c.prog (l,k.tail.isEmpty) π)
    (last : k.getLast? = some (.label l)) (source : SourceDemand c A π k) : False := by
  obtain ⟨Φ,j,reach,_,matched,_⟩ := source
  have invariant : ∀ q, Pending (c.widening A) π q → LabelFree c.prog (l,k.tail.isEmpty) q := by
    intro q path
    induction path with
    | here => exact free
    | read _ edge _ ih => exact ih.read edge
  have endKey : k.getLast? = some (.label j) := Key.Matches.last_label matched
  rw [last] at endKey
  cases endKey
  have shape := Key.Matches.root_status matched
  cases invariant _ reach with
  | input _ _ _ _ different => exact different (by rw [shape])

theorem WideKey.guarded (setup : Setup c A) (need : WideKey c A π guards k) :
    GuardedDemand c A π guards k :=
  ⟨need.1,fun _ last => need.2.map setup setup (QueryTheorems.extends_refl c)
    (fun _ src free => free.absent last src)⟩

theorem GuardedDemand.cover (setup : Setup c A) (need : SemanticNeeded c A π k) :
    GuardedDemand c A π guards k := (WideKey.cover setup need).guarded setup

theorem GuardedDemand.shrinks (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (later : GuardedDemand t A π guards k) : GuardedDemand c A π guards k := by
  refine ⟨WideDemand.shrinks setup valid ext later.1,fun l last =>
    WidePass.map (later.2 l last) setup valid ext ?_⟩
  rw [ext.1]
  exact fun _ h => h

theorem GuardedDemand.irrelevance (setup : Setup c A) (valid : Setup t A)
    (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (agree : ∀ j, GuardedDemand c A e.place guards j ∨ Known c A e.place j → t.req j = c.req j) :
    f.outcome.value? = e.outcome.value? :=
  WideKey.irrelevance (guards := guards) setup valid law total hp hd ha entry other eq
    (fun j h => agree j (h.imp_left (WideKey.guarded setup)))

end Lemma.Ir
