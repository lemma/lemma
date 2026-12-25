module
public import Proofs.Veto.ScalarRoutes

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

open QueryDepthW.Rank

/-- Only the listed coordinates of the assignment constrain the result.
The range describes possible values on the chosen assignments, not all
results of the expression on arbitrary inputs. -/
structure Realizes (c : Ctx) (D : Definition) (x : Expr) (range : Set Value)
    (uses : List Nat) (assign : Nat → ReqVal) : Prop where
  legal : ∀ i ∈ uses, RootInput D i
  full : ∀ {t A es owner o}, Setup t A → TotalLaw t es → t.prog = c.prog → t.δ = c.δ →
    (∀ i ∈ uses, t.req [.label i] = some (assign i)) →
    Memo.ofEntries es ⟨t.rootInstance.frame owner,x⟩ = some o →
    ∃ v ∈ range, o = .val v
  missing : ∀ {t A es owner o j}, Setup t A → TotalLaw t es → t.prog = c.prog →
    t.req [.label j] = none → j ∈ uses →
    (∀ i ∈ uses, i ≠ j → t.req [.label i] = some (assign i)) →
    Memo.ofEntries es ⟨t.rootInstance.frame owner,x⟩ = some o → Missing j o

variable {c t : Ctx} {D : Definition} {i j l owner : Nat} {m : MemberDecl}
  {A : Annotations} {x y : Expr} {ty : Ty} {v : Value} {r s u : Set Value}
  {xs ys : List Nat} {a f : Nat → ReqVal} {b : Bool}

theorem Realizes.fixed (root : RootGuard c D l m) (assigned : a l = .bool b)
    (tree : GuardedTree c D l b a x xs v) : Realizes c D x {v} xs a where
  legal i h := tree.inputs root i (List.mem_cons_of_mem _ h)
  full := by
    intro t A es owner o valid law prog prec supplied read
    exact ⟨v,rfl,tree.evaluation root assigned law prog prec supplied _ _ read⟩
  missing valid law prog absent used others read :=
    fixed_missing tree root assigned valid law prog absent used others read

theorem Realizes.restrict (route : Realizes c D x r xs a)
    (agree : ∀ i ∈ xs, a i = f i) (sub : r ⊆ s) : Realizes c D x s xs f where
  legal := route.legal
  full valid law prog prec supplied read := by
    obtain ⟨v,hv,eq⟩ := route.full valid law prog prec
      (fun i hi => by rw [agree i hi]; exact supplied i hi) read
    exact ⟨v,sub hv,eq⟩
  missing valid law prog absent used others read :=
    route.missing valid law prog absent used
      (fun i hi ne => by rw [agree i hi]; exact others i hi ne) read

theorem Realizes.reference (defn : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member i = some m) (route : Realizes c D m.expr r xs a) :
    Realizes c D (.name i) r xs a where
  legal := route.legal
  full valid law prog prec supplied read :=
    route.full valid law prog prec supplied (named_read law (by rw [prog]; exact defn) member read)
  missing valid law prog absent used others read :=
    route.missing valid law prog absent used others
      (named_read law (by rw [prog]; exact defn) member read)

theorem Realizes.choice (root : RootGuard c D l m) (assigned : a l = .bool b)
    (route : Realizes c D (if b then y else x) r xs a) :
    Realizes c D (.choose x [(.name l,y)] ty) r (l :: xs) a where
  legal i h := by
    rcases List.mem_cons.mp h with rfl | mem
    · exact ⟨_,root.member,root.input,by rw [root.boolean]; trivial⟩
    exact route.legal i mem
  full valid law prog prec supplied read :=
    route.full valid law prog prec (fun i hi => supplied i (List.mem_cons_of_mem _ hi))
      (selected_read root law prog ((supplied l List.mem_cons_self).trans (congrArg some assigned)) read)
  missing := by
    intro t A es owner o j valid law prog absent used others read
    by_cases same : l = j
    · subst j
      exact choice_missing root valid law prog absent read
    exact route.missing valid law prog absent ((List.mem_cons.mp used).resolve_left (Ne.symm same))
      (fun i hi => others i (List.mem_cons_of_mem _ hi))
      (selected_read root law prog ((others l List.mem_cons_self same).trans
        (congrArg some assigned)) read)

theorem Realizes.binary {op : Op} (left : Realizes c D x r xs a) (right : Realizes c D y s ys a)
    (total : ∀ p ∈ r, ∀ q ∈ s, ∃ z ∈ u, op.apply c.δ [p,q] = some (.ok z)) :
    Realizes c D (.prim op [x,y]) u (xs ++ ys) a where
  legal i h := (List.mem_append.mp h).elim (left.legal i) (right.legal i)
  full valid law prog prec supplied read := by
    obtain ⟨_,step⟩ := memo_step law read
    cases step with
    | prim gets applied =>
      cases gets with
      | cons first rest =>
        cases rest with
        | cons second tail =>
          cases tail
          obtain ⟨p,hp,eq⟩ := left.full valid law prog prec
            (fun i hi => supplied i (List.mem_append_left _ hi)) first
          obtain ⟨q,hq,eq'⟩ := right.full valid law prog prec
            (fun i hi => supplied i (List.mem_append_right _ hi)) second
          obtain ⟨z,hz,ok⟩ := total p hp q hq
          rw [eq,eq'] at applied
          simp [strict,Outcome.IsVal,Outcome.value?,primOut,prec,ok] at applied
          exact ⟨z,hz,applied.symm⟩
  missing valid law prog absent used others read := by
    obtain ⟨_,step⟩ := memo_step law read
    cases step with
    | prim gets applied =>
      cases gets with
      | cons first rest =>
        cases rest with
        | cons second tail =>
          cases tail
          rcases List.mem_append.mp used with h | h
          · exact (left.missing valid law prog absent h
              (fun i hi => others i (List.mem_append_left _ hi)) first).strict List.mem_cons_self applied
          · exact (right.missing valid law prog absent h
              (fun i hi => others i (List.mem_append_right _ hi)) second).strict (by simp) applied

theorem Realizes.probe (defn : c.prog.definitions[c.prog.root]? = some D)
    (tree : InspectionTree D x xs) :
    Realizes c D (.isVeto x) {v | ∃ b, v = .bool b} xs a where
  legal := tree.inputs
  full := by
    intro t A es owner o valid law prog prec supplied read
    obtain ⟨_,e,hit,pos,value⟩ := RKA.entry_of_memo read
    obtain ⟨_,operand,_,found,loc,_,decision⟩ := law.1.inspection hit pos
    have empty : ∀ j, ¬ SourceDemand t A operand.place j := by
      intro j src
      rw [loc] at src
      obtain ⟨i,hi,rfl⟩ := tree.source (by rw [prog]; exact defn) src
      obtain ⟨_,_,_,_,_,no,_⟩ := src
      cases no.symm.trans (supplied i hi)
    obtain ⟨b,eq⟩ := (inspection_decided valid law (List.mem_of_getElem? found)).mp empty
    exact ⟨_,⟨b,rfl⟩,value.symm.trans (decision.trans eq)⟩
  missing := by
    intro t A es owner o j valid law prog absent used others read
    have definition : t.prog.definitions[t.prog.root]? = some D := by rw [prog]; exact defn
    have node := InspectionTree.probe tree
    obtain ⟨s,source,present⟩ := (node.required (c := t) (out := owner) definition used).present
      law rfl absent o read
    obtain ⟨_,e,hit,pos,value⟩ := RKA.entry_of_memo read
    obtain ⟨k,key,demand⟩ := source_coverage t t A es valid valid law
      (QueryTheorems.extends_refl _) e (List.mem_of_getElem? hit) s (value.symm ▸ source) present
    rw [pos] at demand
    obtain ⟨i,hi,rfl⟩ := node.source definition demand
    obtain ⟨_,_,_,_,_,no,_⟩ := demand
    have eq : i = j := by
      by_contra ne
      cases no.symm.trans (others i hi ne)
    exact ⟨s,source,present,eq ▸ key⟩

end Lemma.Ir.ScalarRoutes
