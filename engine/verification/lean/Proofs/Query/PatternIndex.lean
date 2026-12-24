module
public import Proofs.Query.WideExclusion

@[expose] public section

namespace Lemma.Ir.PatternWitness.Work

variable [DecidableEq Place]

abbrev Rows := Place → List Place

def link (y : Place) (rows : Rows) (x : Place) : Rows :=
  Function.update rows x (y :: rows x)

def register (needs : Place → Option (List Place)) (rows : Rows) (y : Place) : Rows :=
  (edges (needs y)).foldl (link y) rows

def reverseIndex (needs : Place → Option (List Place)) (places : List Place) : Rows :=
  places.foldl (register needs) (fun _ => [])

theorem link_count (xs : List Place) (rows : Rows) (x y z : Place) :
    ((xs.foldl (link z) rows) x).count y =
      (rows x).count y + if z = y then xs.count x else 0 := by
  induction xs generalizing rows with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih,List.count_cons]
    by_cases h : a = x
    · subst a
      by_cases hz : z = y <;> simp [link,hz]
      omega
    · simp [link,h,Ne.symm h]

theorem register_count (needs : Place → Option (List Place)) (places : List Place)
    (nd : places.Nodup) (rows : Rows) (x y : Place) :
    ((places.foldl (register needs) rows) x).count y =
      (rows x).count y + if y ∈ places then (edges (needs y)).count x else 0 := by
  induction places generalizing rows with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.foldl_cons,ih tail,register,link_count]
    by_cases h : a = y
    · subst a; simp [fresh]
    · simp [h,Ne.symm h]

theorem indexed (needs : Place → Option (List Place)) {places : List Place}
    (nd : places.Nodup) : Indexed needs (reverseIndex needs places) places := by
  intro x y
  simp only [reverseIndex,register_count needs places nd,List.count_nil,zero_add]

def run (needs : Place → Option (List Place)) (places : List Place) (slack : Place → Nat := fun _ => 0) :=
  drain (reverseIndex needs places) places.length (start needs slack places) []

variable {c : Ctx} {A : Annotations} {π g : Place} {es : List Entry}
  {guards : List Place} {b : Bool} {facts : Facts} {p : Key}

theorem Closure.run_iff {needs : Place → Option (List Place)} {slack : Place → Nat}
    {target : Place → Prop} (rules : Closure es needs slack target)
    (unique : (es.map Entry.place).Nodup) (entry : HasEntry es π) :
    π ∈ run needs (es.map Entry.place) slack ↔ target π :=
  (finished rules (indexed _ unique) _ _ [] (Nat.le_refl _)
    (initial unique) .nil (List.nil_subset _) (by simp)).2.2 π entry

theorem run_spec (ok : facts.Correct c A es guards)
    (law : TotalLaw c es) (active : g ∈ guards) (entry : HasEntry es π) :
    π ∈ run (facts.requires c.prog g b (facts.hits p)) (es.map Entry.place) ↔
      π ∈ facts.rounds c.prog (es.map Entry.place) g b (facts.hits p)
        (es.map Entry.place).length := by
  rw [ok.rounds (fun h => ok.hits h) law entry active]
  exact (ok.exclusion_inputs (fun h => ok.hits h) law active).closure.run_iff law.1.1 entry

end Lemma.Ir.PatternWitness.Work
