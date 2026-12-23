module
public import Specification.Ir.ListRestorationRows
public import Specification.Ir.Soundness

@[expose] public section

namespace Lemma.Ir.RecursiveRows

variable {P : Program} {A : Annotations} {d l x y : Nat}

/-- The runtime captures the already resolved member place. This removes
the intermediate name lookup and retains the member's source location. -/
theorem capture_length {D : Definition} {i : Instance} {args : List (Nat × Nat)}
    (resolved : ∀ a ∈ args, (D.member a.2).isSome) :
    (capture D i args).map Prod.fst = args.map Prod.fst := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (resolved a (by simp))
    specialize ih fun b hb => resolved b (by simp [hb])
    simp [capture, hm] at ih ⊢
    exact ih

theorem captured {D : Definition} {i : Instance} {args : List (Nat × Nat)}
    {row : Instance} {m : MemberDecl}
    (made : row.arguments = capture D i args)
    (resolved : ∀ a ∈ args, (D.member a.2).isSome)
    (unique : (args.map Prod.fst).Nodup)
    (mem : (x,y) ∈ args) (hm : D.member y = some m) :
    row.argument x = some (.pending m.expr (i.frame y)) := by
  have item : (x, Thunk.pending m.expr (i.frame y)) ∈ row.arguments := by
    rw [made]
    exact List.mem_filterMap.mpr ⟨(x,y),mem,by simp [hm]⟩
  have distinct : (row.arguments.map Prod.fst).Nodup := by
    rw [made, capture_length resolved]
    exact unique
  cases eq : row.argument x with
  | none =>
    have found : (row.arguments.find? (·.1 = x)).isSome :=
      List.find?_isSome.mpr ⟨_,item,by simp⟩
    have present : (row.argument x).isSome := by
      rw [Instance.argument, Option.isSome_map]
      exact found
    simp [eq] at present
  | some t =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp eq
    have lab := List.find?_some ha
    simp only [decide_eq_true_eq] at lab
    have same := List.inj_on_of_nodup_map distinct (List.mem_of_find?_eq_some ha) item lab
    rw [same]

theorem captured_step {D : Definition} {i row : Instance} {args : List (Nat × Nat)}
    {m : MemberDecl} {c : Ctx} {M : Memo} {o : Outcome} {fb : Option Expr}
    (made : row.arguments = capture D i args)
    (resolved : ∀ a ∈ args, (D.member a.2).isSome)
    (unique : (args.map Prod.fst).Nodup)
    (mem : (x,y) ∈ args) (hm : D.member y = some m)
    (read : M ⟨i.frame y,m.expr⟩ = some o) :
    Step c M ⟨row.frame x, .given x fb⟩ [⟨i.frame y,m.expr⟩] o :=
  .givenBound (captured made resolved unique mem hm) (.pending read)

variable {D R : Definition} {list : MemberDecl} {args : List (Nat × Nat)}
  {i : Instance} {r : Nat}

theorem resolved (ok : Assignments D R A d r list args) :
    ∀ a ∈ args, (D.member a.2).isSome := by
  intro a ha
  obtain ⟨_,_,_,_,_,hm,_⟩ := ok.2 a ha
  exact Option.isSome_of_eq_some hm

theorem descendant_cycle_excluded (ok : Assignments D R A d r list args)
    (mem : (x,y) ∈ args) (h : (A.member d y).rank = (A.member r x).rank)
    {e : Expr} {S : Finset Nat} {T : Ty} {b : Bool} {a : Ann}
    (occ : (Expr.project e l S T,b,a) ∈ D.occs A d)
    (here : a.rank = (A.member d y).rank) (target : r ∈ S) :
    (A.member r l).rank ≠ a.rank := by
  obtain ⟨_,_,_,_,_,_,_,_,jump⟩ := ok.2 _ mem
  rcases jump with lt | ⟨_,_,_,up⟩
  · exact False.elim (Nat.ne_of_lt lt h)
  · rw [here]
    exact up _ _ _ _ _ _ occ here r target

/-- Instantiating a supplied row preserves typing of each suspended
argument, including the first edge into a different row definition. -/
theorem capture_typed (ok : Assignments D R A i.definition r list args)
    (owner : P.definitions[i.definition]? = some D) (target : P.definitions[r]? = some R)
    (hi : InstTy P A i)
    (typed : ∀ m ∈ D.members, Typed P ⟨i.definition, []⟩ m.expr m.ty)
    (p : Key) :
    InstTy P A (.mk r p (capture D i args)) := by
  apply InstTy.mk
  · intro a ha
    obtain ⟨u,hu,eq⟩ := List.mem_filterMap.mp ha
    obtain ⟨_,t,m,ht,hg,hm,_⟩ := ok.2 _ hu
    simp only [hm,Option.map_some,Option.some.injEq] at eq
    subst a
    exact ⟨R,t,target,ht,hg⟩
  · intro a ha E t he ht
    obtain ⟨u,hu,eq⟩ := List.mem_filterMap.mp ha
    obtain ⟨_,v,m,hv,_,hm,ty,ordinary,_⟩ := ok.2 _ hu
    simp only [hm,Option.map_some,Option.some.injEq] at eq
    subst a
    cases Option.some.inj (target.symm.trans he)
    cases Option.some.inj (hv.symm.trans ht)
    have mem : m ∈ D.members := List.mem_of_find?_eq_some hm
    have frame : FrameTy P A (i.frame u.2) ⟨i.definition,[]⟩ :=
      .mk (by simp) hi rfl rfl (by simp [Instance.frame,Frame.binders])
    apply ThunkTy.pending frame (.member owner mem) (typed m mem)
    refine ⟨by rw [ty]; exact .refl _, ?_⟩
    rintro ⟨k, h|h⟩ <;> simp [h, Transferable, Elem.NoInstance] at ordinary

/-- Equal-rank recursion depends on path depth only. Discarding the
captured thunks therefore transports actual child edges to the already
well-founded supplied-row relation. -/
def forget (i : Instance) : Instance := .mk i.definition i.path []

theorem capture_edge {j n : Nat} {c : Ctx}
    (req : c.req (i.path ++ [.label l]) = some (.rows n)) (pos : j < n) :
    Supplied c (fun _ _ => [])
      (forget (.mk i.definition (i.path ++ [.label l, .position (j+1)]) (capture D i args)))
      (forget i) := by
  refine ⟨l,n,req,List.mem_map.mpr ⟨j,List.mem_range.mpr pos,?_⟩⟩
  rfl

theorem captured_origin {P : Program} {i : Instance} {l : Nat}
    {a : Nat × Thunk} (ha : a ∈ (P.definitions[i.definition]?).toList.flatMap
      fun D => capture D i (P.rowArguments i.definition l)) :
    ∃ D y m, P.definitions[i.definition]? = some D ∧ D.member y = some m ∧
      a.2 = .pending m.expr (i.frame y) := by
  obtain ⟨D,hD,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨b,_,h⟩ := List.mem_filterMap.mp ha
  cases hm : D.member b.2 with
  | none => simp [hm] at h
  | some m =>
    simp [hm] at h
    exact ⟨D,b.2,m,by simpa using hD,hm,by rw [← h]⟩

theorem row_instance_eq (hd : P.definitions[i.definition]? = some D)
    (hl : D.member l = some list) (j : Nat) :
    P.rowInstance i l r j =
      .mk r (i.path ++ [.label l,.position j]) (capture D i list.rowArguments) := by
  simp [Program.rowInstance, Program.rowArguments, hd, hl]

theorem row_typed (hd : P.definitions[i.definition]? = some D)
    (hl : D.member l = some list)
    (decl : list.ty = .list (.inst {r}) ∨ list.ty = .list (.row r))
    (ok : P.RowArgumentsOk A i.definition list)
    (hi : InstTy P A i)
    (typed : ∀ m ∈ D.members, Typed P ⟨i.definition, []⟩ m.expr m.ty)
    (j : Nat) :
    InstTy P A (P.rowInstance i l r j) := by
  rw [row_instance_eq hd hl]
  by_cases empty : list.rowArguments = []
  · rw [empty]
    exact .mk (by simp [capture]) (by simp [capture])
  obtain ⟨_,s,E,F,he,hf,hs,valid⟩ := ok empty
  cases Option.some.inj (hd.symm.trans he)
  have same : s = r := by
    rcases decl with h|h <;> simp [h] at hs <;> exact hs.symm
  subst s
  exact capture_typed valid hd hf hi typed _

theorem row_sealed {c : Ctx} {j : Nat} (hd : c.prog.definitions[i.definition]? = some D)
    (hl : D.member l = some list) (site : c.evidence.site i.path = some i.definition)
    (mem : (x,y) ∈ list.rowArguments) :
    c.evidence.Sealed (c.prog.rowInstance i l r j).path x := by
  refine Or.inr ⟨i.path,i.definition,l,j,rfl,site,?_⟩
  change x ∈ (c.prog.rowArguments i.definition l).map Prod.fst
  simp only [Program.rowArguments, hd, hl, Option.bind_some, Option.toList_some,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.mem_map.mpr ⟨(x,y),mem,rfl⟩

theorem row_given {c : Ctx} {M : Memo} {j : Nat} {o : Outcome} {fb : Option Expr}
    (hd : c.prog.definitions[i.definition]? = some D) (hl : D.member l = some list)
    (ok : Assignments D R c.ann i.definition r list list.rowArguments)
    (mem : (x,y) ∈ list.rowArguments) {m : MemberDecl} (hm : D.member y = some m)
    (read : M ⟨i.frame y,m.expr⟩ = some o) :
    Step c M ⟨(c.prog.rowInstance i l r j).frame x,.given x fb⟩ [⟨i.frame y,m.expr⟩] o := by
  rw [row_instance_eq hd hl]
  exact captured_step rfl (resolved ok) ok.1 mem hm read

theorem disjoint_children {a b : Nat} (ne : a ≠ b) :
    (P.rowInstance i l r a).path ++ [.label x] ≠
    (P.rowInstance i l r b).path ++ [.label x] := by
  simp [Program.rowInstance, Instance.path, ne]

end Lemma.Ir.RecursiveRows
