module
public import Proofs.Plan.OccLean
public import Proofs.Plan.Pl2Roots
public import Proofs.Bounds.GuardUnconditionalRows

/-! Charge each direct argument once to a child of an evidence node.
The sum over a frame is bounded by the trees at its definition, even
if the same operand is repeated in a large primitive application. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Classical Lemma.Link QueryDepthW QueryDepthW.Rank

private theorem children_cost (ps : List Ann) :
    ps.length + (ps.map fun a => a.size - 1).sum ≤ (ps.map Ann.size).sum := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    obtain ⟨r,l,parts⟩ := a
    simp only [List.map_cons,List.sum_cons,List.length_cons,Typing.Ann.size_node]
    omega

private theorem tree_cost (n : Nat) (e : Expr) (b : Bool) (a : Ann) :
    ((Expr.occFuel n b a e).map fun x => x.2.2.parts.length).sum ≤ a.size - 1 := by
  induction n generalizing e b a with
  | zero => simp [Expr.occFuel]
  | succ n ih =>
    rw [Expr.occFuel_succ,List.map_cons,List.sum_cons,List.map_flatMap,List.flatMap_def,
      List.sum_flatten,List.map_map]
    have sub := ((children_anns_prefix b a e).sublist.map (fun x => x.size - 1)).sum_le_sum
      (fun _ _ => Nat.zero_le _)
    rw [List.map_map] at sub
    apply le_trans (Nat.add_le_add_left ((List.sum_le_sum (fun x _ => ih x.1 x.2.2 x.2.1)).trans sub) _)
    have h := children_cost a.parts
    obtain ⟨r,l,ps⟩ := a
    rw [Typing.Ann.size_node,Nat.add_sub_cancel_left]
    exact h

theorem definition_cost {P : Program} {A : Annotations} {d : Nat} {D : Definition}
    (get : P.definitions[d]? = some D) :
    ((D.occs A d).map fun x => x.2.2.parts.length).sum ≤ Annotations.spotNodes P A := by
  refine le_trans ?_ (rootsOf_size_le_spot get)
  unfold Definition.occs Definition.roots
  rw [List.flatMap_map,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
  apply List.sum_le_sum
  intro x _
  exact (tree_cost _ x.2.1 false x.2.2).trans (Nat.sub_le _ _)

noncomputable def inFrame (Φ : Frame) (y : Place) : Bool :=
  decide (y.frame = Φ ∧ y.expr.strictParts.length ≠ 0)

theorem frame_cost {c : Ctx} {es : List Entry} (setup : Setup c c.ann)
    (law : TotalLaw c es) (Φ : Frame) (ps : List Place) (sub : ps.Sublist (es.map Entry.place)) :
    ((ps.filter (inFrame Φ)).map fun y => y.expr.strictParts.length).sum ≤
      Annotations.spotNodes c.prog c.ann := by
  let ys := ps.filter (inFrame Φ)
  let d := Φ.instance.definition
  have inside : ∀ y ∈ ys, y.frame = Φ ∧ y.expr.strictParts.length ≠ 0 :=
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have reach : ∀ y ∈ ys, ∃ D, c.prog.definitions[d]? = some D ∧
      (y.expr,y.expr.parts.length) ∈ (D.occs c.ann d).map fun x => (x.1,x.2.2.parts.length) := by
    intro y mem
    obtain ⟨same,ne⟩ := inside y mem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (sub.subset (List.mem_filter.mp mem).1)
    obtain ⟨Γ,ops,a,occ⟩ := Works.good_occR (RKA.answer_good_w0 setup law (stepHyp setup) e he)
    have notSize : ¬ e.place.expr.IsSizeOf := by
      intro size
      apply ne
      generalize e.place.expr = x at size ⊢
      cases x <;> simp [Expr.IsSizeOf,Expr.strictParts,Expr.bodyOp?] at size ⊢
    obtain ⟨D,r,hd,hr,_,b,hit⟩ := occ.reach notSize
    have count : a.parts.length = e.place.expr.parts.length := (occ.ranked setup.planned.hranked).length_eq
    rw [same] at hd hr
    exact ⟨D,hd,List.mem_map.mpr ⟨(_,b,a), List.mem_flatMap.mpr
      ⟨r.2,List.mem_map.mpr ⟨r,hr,rfl⟩,hit⟩,by simp [count]⟩⟩
  change (ys.map _).sum ≤ _
  cases get : c.prog.definitions[d]? with
  | none =>
    have empty : ys = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y mem
      obtain ⟨_,h,_⟩ := reach y mem
      simp [get] at h
    simp [empty]
  | some D =>
    let f := fun y : Place => (y.expr,y.expr.parts.length)
    have unique : (ys.map f).Nodup := by
      apply ((law.1.1.sublist sub).filter (inFrame Φ)).map_on
      intro x hx y hy eq
      have xx := (inside _ hx).1
      have yy := (inside _ hy).1
      have expr : x.expr = y.expr := congrArg Prod.fst eq
      cases x; cases y
      simp only [Place.mk.injEq]
      exact ⟨xx.trans yy.symm,expr⟩
    have subset : ys.map f ⊆ (D.occs c.ann d).map fun x => (x.1,x.2.2.parts.length) := by
      intro x mem
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
      obtain ⟨D',hd,h⟩ := reach y hy
      cases Option.some.inj (get.symm.trans hd)
      exact h
    obtain ⟨zs,perm,inc⟩ := unique.subperm subset
    have mass := (inc.map Prod.snd).sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [(perm.map Prod.snd).sum_eq] at mass
    simp only [List.map_map,Function.comp_def,f] at mass
    apply le_trans _ (mass.trans (definition_cost get))
    exact List.sum_le_sum (fun y _ => QueryTop.strictParts_le_parts y.expr)

end Lemma.Ir.Execution.Conditions
