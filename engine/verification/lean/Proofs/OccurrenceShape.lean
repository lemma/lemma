module
public import Proofs.TypeSound.P_OccB

@[expose] public section

namespace Lemma.Ir

private theorem child_shape {a pa : Ann} {e p : Expr} (fit : Ann.Fits a e)
    (part : (p,pa) ∈ e.parts.zip a.parts) : Ann.Fits pa p := by
  cases fit with
  | node _ children =>
    rw [← List.zip_swap] at children
    exact children (pa,p) (List.mem_map.mpr ⟨_,part,rfl⟩)

/-- Shape evidence follows occurrences, including synthetic size expressions.
No request or length estimate is needed. -/
theorem Occ.fits {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} (occ : Occ P A d Γ ns e a) (shape : Shaped P A) :
    Ann.Fits a e := by
  induction occ with
  | @member D m hd hm =>
    exact shape d D hd (m.expr,A.member d m.label)
      (Definition.mem_roots.mpr (.inl ⟨m,hm,rfl⟩))
  | @size D t r hd ht hr =>
    exact shape d D hd (r.size,A.size d t.measure r.name)
      (Definition.mem_roots.mpr (.inr ⟨t,ht,r,hr,rfl⟩))
  | sizeOf => exact .node rfl (by simp [Ann.parts])
  | part _ hp _ _ ih => exact child_shape ih hp
  | operand _ hb hp ih => exact child_shape ih (by simp [Expr.parts_of_bodyOp hb,hp])
  | body _ hb hp _ _ ih => exact child_shape ih (by simp [Expr.parts_of_bodyOp hb,hp])
  | fallback _ hp ih => exact child_shape ih hp

theorem Occ.arity {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} (occ : Occ P A d Γ ns e a) (shape : Shaped P A) :
    a.parts.length = e.parts.length := by
  cases occ.fits shape with
  | node hl _ => exact hl

end Lemma.Ir
