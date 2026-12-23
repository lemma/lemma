module
public import Proofs.RecursiveRowAdmission
public import Proofs.RankSpec

@[expose] public section

namespace Lemma.Ir
namespace RankFamC

/-- A part of an occurrence of a root is an occurrence of the root. -/
theorem occ_part_mem {a : Ann} {rt e' p : Expr} {a' pa : Ann} {b : Bool}
    (hm : (e', b, a') ∈ Expr.occ a rt) (hp : (p, pa) ∈ e'.parts.zip a'.parts) :
    ∃ b', (p, b', pa) ∈ Expr.occ a rt := by
  obtain ⟨c, hc, h1, h2⟩ := Expr.children_cover (b := b) hp
  have := Expr.mem_occ_child hm hc
  simp only at h1 h2
  rw [h1, h2] at this
  exact ⟨_, this⟩

/-- An occurrence that is no size of a unit is an occurrence of a root of the definition, with the
member the root is the expression of. -/
theorem _root_.Lemma.Ir.OccR.reach {P : Program} {A : Annotations} {d : Nat} {Γ : Scope}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann}
    (h : OccR P A d Γ ops oe ow e a) :
    ¬ e.IsSizeOf → ∃ (D : Definition) (r : Option Nat × Expr × Ann), P.definitions[d]? = some D ∧
      r ∈ D.rootsOf A d ∧ r.1 = ow ∧ ∃ b, (e, b, a) ∈ Expr.occ r.2.2 r.2.1 := by
  have hne : ∀ {e p : Expr}, p ∈ e.parts → ¬ e.IsSizeOf := by
    intro e p hp hs
    cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hp
  induction h with
  | @member D m hD hm =>
    intro _
    refine ⟨D, (some m.label, m.expr, A.member d m.label), hD, ?_, rfl, false, ?_⟩
    · unfold Definition.rootsOf
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨m, hm, rfl⟩))
    · simp [Expr.occ, Expr.occFuel_succ]
  | @size D t r hD ht hr =>
    intro _
    refine ⟨D, (none, r.size, A.size d t.measure r.name), hD, ?_, rfl, false, ?_⟩
    · unfold Definition.rootsOf
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨t, ht, List.mem_map.mpr ⟨r, hr, rfl⟩⟩))
    · simp [Expr.occ, Expr.occFuel_succ]
  | sizeOf hD ht hr => intro hs; exact absurd trivial hs
  | @part Γ ops oe ow e p a pa ho hp hn hg ih =>
    intro _
    obtain ⟨D, r, hD, hr, hro, b, hm⟩ := ih (hne (List.of_mem_zip hp).1)
    obtain ⟨b', hm'⟩ := occ_part_mem hm hp
    exact ⟨D, r, hD, hr, hro, b', hm'⟩
  | @operand Γ ops oe ow e l b a al ab ho hb hp ih =>
    intro _
    have hmem : (l, al) ∈ e.parts.zip a.parts := by
      rw [Expr.parts_of_bodyOp hb, hp]; simp
    obtain ⟨D, r, hD, hr, hro, bb, hm⟩ := ih (hne (List.of_mem_zip hmem).1)
    obtain ⟨b', hm'⟩ := occ_part_mem hm hmem
    exact ⟨D, r, hD, hr, hro, b', hm'⟩
  | @body Γ ops oe ow e l b a al ab E ho hb hp hT T₀ hty hrb ih =>
    intro _
    have hmem : (b, ab) ∈ e.parts.zip a.parts := by
      rw [Expr.parts_of_bodyOp hb, hp]; simp
    obtain ⟨D, r, hD, hr, hro, bb, hm⟩ := ih (hne (List.of_mem_zip hmem).1)
    obtain ⟨b', hm'⟩ := occ_part_mem hm hmem
    exact ⟨D, r, hD, hr, hro, b', hm'⟩
  | @fallback Γ ops oe ow l fb a pa f ho hp ih =>
    intro _
    have hmem : (f, pa) ∈ (Expr.given l fb).parts.zip a.parts := by simpa [Expr.parts] using hp
    obtain ⟨D, r, hD, hr, hro, b, hm⟩ := ih (by simp [Expr.IsSizeOf])
    obtain ⟨b', hm'⟩ := occ_part_mem hm hmem
    exact ⟨D, r, hD, hr, hro, b', hm'⟩

end RankFamC

namespace RecursiveRows

variable {c : Ctx} {A : Annotations} {i : Instance} {D R : Definition}
    {l x y r j : Nat} {m : MemberDecl}

/-- The static occurrence scan covers every projection tied to a frame. -/
theorem no_descent {d k : Nat} (hd : c.prog.definitions[d]? = some D)
    (up : InheritedRank D A d k) : ¬ c.Descends A d k := by
  rintro ⟨Γ,ops,oe,ow,e,z,S,T,a,occ,hk,target,hS,equal⟩
  obtain ⟨E,root,hE,mem,_,b,here⟩ := occ.reach (by simp [Expr.IsSizeOf])
  cases Option.some.inj (hd.symm.trans hE)
  have project : (Expr.project e z S T,b,a) ∈ D.occs A d :=
    List.mem_flatMap.mpr ⟨root.2,List.mem_map.mpr ⟨root,mem,rfl⟩,here⟩
  exact up _ _ _ _ _ _ project hk target hS equal

theorem captured_below (hd : c.prog.definitions[i.definition]? = some D)
    (ok : Assignments D R A i.definition r m m.rowArguments)
    (mem : (x,y) ∈ m.rowArguments) :
    c.ArgumentBelow A i (c.prog.rowInstance i l r j) (A.member i.definition y).rank
      (A.member r x).rank := by
  obtain ⟨_,_,_,_,_,_,_,_,jump⟩ := ok.2 _ mem
  rcases jump with strict | ⟨same,_,eq,up⟩
  · exact Or.inl strict
  · subst r
    change (A.member i.definition y).rank = (A.member i.definition x).rank at eq
    refine Or.inr ⟨eq,?_⟩
    have nd := no_descent hd up
    have defn : (c.prog.rowInstance i l i.definition j).definition = i.definition := rfl
    change ¬ c.Descends A i.definition (A.member i.definition y).rank at nd
    simp only [← eq,Ctx.rowHeight,defn,nd,↓reduceIte]
    change i.path.length < (i.path ++ [Segment.label l,.position j]).length
    simp

theorem captured_lower (hS : StructuralSetup c A)
    (hd : c.prog.definitions[i.definition]? = some D) (hl : D.member l = some m)
    (ok : Assignments D R A i.definition r m m.rowArguments)
    (mem : (x,y) ∈ m.rowArguments) {s : MemberDecl} (hs : D.member y = some s)
    {fb : Option Expr}
    (hne : ∃ a b, c.Tied A ⟨(c.prog.rowInstance i l r j).frame x,.given x fb⟩ a b) :
    c.Lower A ⟨i.frame y,s.expr⟩ ⟨(c.prog.rowInstance i l r j).frame x,.given x fb⟩ := by
  have cap : (c.prog.rowInstance i l r j).argument x = some (.pending s.expr (i.frame y)) := by
    rw [row_instance_eq hd hl]
    exact captured rfl (resolved ok) ok.1 mem hs
  have label : s.label = y := by simpa using List.find?_some hs
  have occ : OccR c.prog A i.definition ⟨i.definition,[]⟩ [] (i.frame y).operators
      (i.frame y).owner s.expr (A.member i.definition y) := by
    rw [← label]
    exact .member hd (List.mem_of_find?_eq_some hs)
  refine Ctx.lower_argument hS cap hne
    ⟨(A.member i.definition y).rank,(A.member i.definition y).layer,?_,
      captured_below (l := l) (j := j) hd ok mem⟩
  exact Ctx.tied_of_occ (hS.member_not_sizeOf hd hs) rfl occ

theorem row_argument_inv {t : Thunk} (hd : c.prog.definitions[i.definition]? = some D)
    (hl : D.member l = some m)
    (harg : (c.prog.rowInstance i l r j).argument x = some t) :
    ∃ z n, (x,z) ∈ m.rowArguments ∧ D.member z = some n ∧ t = .pending n.expr (i.frame z) := by
  rw [row_instance_eq hd hl] at harg
  obtain ⟨a,ha,ht⟩ := Option.map_eq_some_iff.mp harg
  have lab := List.find?_some ha
  simp only [decide_eq_true_eq] at lab
  have found : a ∈ capture D i m.rowArguments := List.mem_of_find?_eq_some ha
  obtain ⟨⟨u,z⟩,mem,src⟩ := List.mem_filterMap.mp found
  obtain ⟨n,hn,eq⟩ := Option.map_eq_some_iff.mp src
  cases eq
  cases lab
  exact ⟨z,n,mem,hn,ht.symm⟩

theorem row_key_unbound (intake : c.Intake) (hd : c.prog.definitions[i.definition]? = some D)
    (hl : D.member l = some m) (site : c.evidence.site i.path = some i.definition)
    (request : c.req ((c.prog.rowInstance i l r j).path ++ [.label x]) ≠ none) :
    (c.prog.rowInstance i l r j).argument x = none := by
  obtain ⟨p,z,_,_,_,path,_,_,_,_,_,openKey⟩ := intake.legal _ request
  obtain ⟨eq,hz⟩ := List.append_inj' path (by simp)
  have ex : x = z := by simpa using hz
  subst p z
  cases arg : (c.prog.rowInstance i l r j).argument x with
  | none => rfl
  | some t =>
    obtain ⟨z,_,mem,_⟩ := row_argument_inv hd hl arg
    exact False.elim (openKey (row_sealed hd hl site mem))

theorem assignments_of_capture (hS : StructuralSetup c A)
    (hd : c.prog.definitions[i.definition]? = some D) (hl : D.member l = some m)
    (decl : m.ty = .list (.inst {r}) ∨ m.ty = .list (.row r))
    (mem : (x,y) ∈ m.rowArguments) :
    ∃ E, c.prog.definitions[r]? = some E ∧ Assignments D E A i.definition r m m.rowArguments := by
  have ok := (hS.typed.2.2 _ D hd).2.1 m (List.mem_of_find?_eq_some hl)
  obtain ⟨_,s,E,F,he,hf,hs,valid⟩ := ok.2.2.2.2.2.2.2.2.2 (List.ne_nil_of_mem mem)
  cases Option.some.inj (hd.symm.trans he)
  have same : s = r := by
    rcases decl with h|h <;> simp [h] at hs <;> exact hs.symm
  subst s
  exact ⟨F,hf,valid⟩

end RecursiveRows
end Lemma.Ir
