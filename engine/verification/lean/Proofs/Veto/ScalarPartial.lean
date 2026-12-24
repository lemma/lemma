module
public import Proofs.Veto.ScalarCalls

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

/-- One successful structural path, with a single assignment even when
the same input occurs in several branches or primitive operands. -/
inductive Route (c : Ctx) (D : Definition) (a : Nat → ReqVal) :
    Expr → Set Value → List Nat → Prop where
  | fixed {i n b x xs v} (guard : RootGuard c D i n) (assigned : a i = .bool b)
      (tree : GuardedTree c D i b a x xs v) : Route c D a x {v} xs
  | probe {x xs} (tree : InspectionTree D x xs) :
      Route c D a (.isVeto x) {v | ∃ d, v = .bool d} xs
  | reference {i n r xs} (member : D.member i = some n)
      (child : Route c D a n.expr r xs) : Route c D a (.name i) r xs
  | choice {i n b x y ty r xs} (guard : RootGuard c D i n) (assigned : a i = .bool b)
      (selected : Route c D a (if b then y else x) r xs) :
      Route c D a (.choose x [(.name i,y)] ty) r (i :: xs)
  | binary {op : Op} {x y r s xs ys} {u : Set Value}
      (lhs : Route c D a x r xs) (rhs : Route c D a y s ys)
      (total : ∀ p ∈ r, ∀ q ∈ s, ∃ z ∈ u, op.apply c.δ [p,q] = some (.ok z)) :
      Route c D a (.prim op [x,y]) u (xs ++ ys)

variable {c t : Ctx} {D : Definition} {owner : Nat}
  {A : Annotations} {x : Expr} {r : Set Value}
  {uses : List Nat} {a : Nat → ReqVal} {k : Key}

theorem Route.sound (route : Route c D a x r uses)
    (definition : c.prog.definitions[c.prog.root]? = some D) :
    Realizes c D x r uses a := by
  induction route with
  | fixed guard h tree => exact .fixed guard h tree
  | probe tree => exact .probe definition tree
  | reference member _ ih => exact .reference definition member ih
  | choice guard h _ ih => exact .choice guard h ih
  | binary _ _ total left right => exact .binary left right total

/-- A supplied value constrains the witness only on the chosen path. -/
def Compatible (c : Ctx) (a : Nat → ReqVal) (uses : List Nat) : Prop :=
  ∀ i ∈ uses, c.req [.label i] = none ∨ c.req [.label i] = some (a i)

def Supported (c : Ctx) (D : Definition) (x : Expr) (k : Key) : Prop :=
  ∃ a r xs, Route c D a x r xs ∧ Compatible c a xs ∧ Reads xs k

private theorem complete_except {j : Nat} (setup : Setup c A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (legal : ∀ i ∈ uses, RootInput D i) (agree : Compatible c a uses) :
    ∃ w, Setup w A ∧ Extends c w ∧
      (∀ i ∈ uses, i ≠ j → w.req [.label i] = some (a i)) ∧
      ∀ i, w.req [.label i] = c.req [.label i] ∨ (i ≠ j ∧ w.req [.label i] = some (a i)) := by
  induction uses with
  | nil => exact ⟨c,setup,QueryTheorems.extends_refl _,by simp,fun _ => .inl rfl⟩
  | cons i is ih =>
    obtain ⟨w,valid,ext,values,keys⟩ := ih
      (fun z hz => legal z (List.mem_cons_of_mem _ hz))
      (fun z hz => agree z (List.mem_cons_of_mem _ hz))
    by_cases old : i = j ∨ w.req [.label i] ≠ none
    · refine ⟨w,valid,ext,?_,keys⟩
      intro z hz ne
      rcases List.mem_cons.mp hz with rfl | mem
      · rcases keys z with h | h
        · exact h.trans ((agree z List.mem_cons_self).resolve_left
            (fun he => old.resolve_left ne (h.trans he)))
        · exact h.2
      · exact values z mem ne
    obtain ⟨n,member,input,scalar⟩ := legal i List.mem_cons_self
    have free : w.req [.label i] = none := by
      by_contra h
      exact old (.inr h)
    obtain ⟨u,ok,more,given,added⟩ := supply_root valid
      (by rw [ext.1]; exact definition) member input scalar free (a i)
    refine ⟨u,ok,ext.trans more,?_,?_⟩
    · intro z hz ne
      rcases List.mem_cons.mp hz with rfl | mem
      · exact given
      · exact more.2.2.2.1 _ _ (values z mem ne)
    · intro z
      by_cases eq : z = i
      · subst z
        exact .inr ⟨fun h => old (.inl h),given⟩
      have stable : u.req [.label z] = w.req [.label z] := by
        cases h : w.req [.label z] with
        | some v => exact more.2.2.2.1 _ _ h
        | none =>
          by_contra present
          rcases added _ present with prev | just
          · exact prev h
          · cases just; contradiction
      rw [stable]
      exact keys z
private theorem partial_target {es : List Entry} (law : TotalLaw t es)
    (prog : t.prog = c.prog) (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩) :
    ∃ e ∈ es, e.place = ⟨c.rootInstance.frame owner,x⟩ ∧
      Memo.ofEntries es ⟨t.rootInstance.frame owner,x⟩ = some e.outcome := by
  have here : t.RootPlace ⟨c.rootInstance.frame owner,x⟩ := by
    simpa only [Ctx.RootPlace,Ctx.rootInstance,prog] using target
  obtain ⟨e,he,loc⟩ := law.2.1 _ (.root here)
  have memo := Memo.ofEntries_of_mem law.1.1 he
  rw [loc] at memo
  exact ⟨e,he,loc,by simpa only [Ctx.rootInstance,prog] using memo⟩

theorem Supported.relevant (support : Supported c D x k)
    (setup : Setup c A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (absent : c.req k = none) : SemanticNeeded c A ⟨c.rootInstance.frame owner,x⟩ k := by
  obtain ⟨a,r,uses,path,agree,j,hj,rfl⟩ := support
  have route := path.sound definition
  obtain ⟨w,valid,ext,given,keys⟩ := complete_except (j := j) setup definition route.legal agree
  have missing := ((keys j).resolve_right (fun h => h.1 rfl)).trans absent
  obtain ⟨n,member,input,scalar⟩ := route.legal j hj
  obtain ⟨t,approved,later,provided,_⟩ := supply_root valid
    (by rw [ext.1]; exact definition) member input scalar missing (a j)
  have filled : ∀ i ∈ uses, t.req [.label i] = some (a i) := by
    intro i hi
    by_cases eq : i = j
    · exact eq.symm ▸ provided
    exact later.2.2.2.1 _ _ (given i hi eq)
  obtain ⟨ts,tlaw⟩ := approved.structural.total
  obtain ⟨g,hg,place,gread⟩ := partial_target tlaw (ext.trans later).1 target
  obtain ⟨value,_,result⟩ := route.full approved tlaw (ext.trans later).1 (ext.trans later).2.1 filled gread
  obtain ⟨es,law⟩ := valid.structural.total
  obtain ⟨e,he,loc,read⟩ := partial_target law ext.1 target
  refine ⟨w,es,ext,valid,law,missing,⟨e,he,loc,route.missing valid law ext.1 missing hj given read⟩,
    t,later,⟨approved,later.1,later.2.1,later.2.2.1,ts,tlaw,g,hg,place,value,result⟩,?_⟩
  rintro u wu _ ⟨ok,_,_,_,entries,total,f,hf,pos,v,out⟩ absent
  have memo := Memo.ofEntries_of_mem total.1.1 hf
  have prog : u.prog = c.prog := (ext.trans wu).1
  have same : c.rootInstance = u.rootInstance := by unfold Ctx.rootInstance; rw [prog]
  rw [pos,same] at memo
  obtain ⟨_,bad,_⟩ := route.missing ok total prog absent hj
    (fun i hi ne => wu.2.2.2.1 _ _ (given i hi ne)) memo
  change f.outcome = .val v at out
  rw [out] at bad
  cases bad
end Lemma.Ir.ScalarRoutes
