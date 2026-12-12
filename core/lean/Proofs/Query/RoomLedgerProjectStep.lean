module
public import Proofs.Query.RoomLedgerEndTree
public import Proofs.Query.RoomLedgerGivenSite

/-! A projection first reads the receiver. Its concrete step can then read one
member. The abstract rule must also cover the member of every possible receiver,
including those missing from the current search memo. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.AbsStep Lemma.Ir.OutcomeReach
  Lemma.Ir.Demand Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Link.QueryAStep Lemma.Link.QuerySearch Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS

variable {w : World} {A : Annotations} {L : Limits} {π q : Place} {Cr Cost : Place → Nat}
  {Φ : Ir.Frame} {x : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}

noncomputable def projectCr (f : Place → Nat) (p : Place) : Nat :=
  if Fam.project p.expr then 2 else f p

noncomputable def projectCost (f : Place → Nat) (p : Place) : Nat :=
  if Fam.project p.expr then 7 else f p

theorem project_search (H : TS.Hyp w A L) (good : GoodP w A ⟨Φ,.project x l ds ty⟩) :
    ProjectStatic w Φ x l ds ty 2 7 := by
  constructor
  · apply two_read_static H good (by rintro ⟨_,h,-⟩; cases h) id rfl (fun _ h => nomatch h)
      (fun k => (Nat.min_le_left 1 k).trans (by decide))
    intro M rs o step
    obtain ⟨tl,rfl,le⟩ := project_read_tail step
    simpa using le
  intro j hj
  obtain ⟨d,Γ,ns,a,_,_,site,_,_,typed⟩ := good_typed H good id
  obtain ⟨pa,part⟩ := TS.occ_part H site.1 rfl id
    (show x ∈ (Expr.project x l ds ty).parts by simp [Expr.parts])
  cases typed with
  | project op members =>
    obtain ⟨j',eq,_,s,hs,mem⟩ := TS.outOK_elem_val (TS.mayOut_ok H hj) (inst_nr j)
      (show PlaceTyW w.ctx.prog A ⟨Φ,x⟩ d Γ ns pa from ⟨part,site.2⟩) op
    cases eq
    simp only [Elem.instDefs,Option.some.injEq] at hs
    subst s
    obtain ⟨_,mt,-⟩ := members _ mem
    obtain ⟨D,m,hd,hm,-⟩ := memberTy_decomp mt
    exact ⟨⟨j.frame l,m.expr⟩,by simp [memberPlace,hd,hm]⟩

theorem project_static (H : TS.Hyp w A L)
    (other : ∀ p, Reached w A p → ¬ p.IsElement → ¬ p.expr.IsSizeOf → ¬ KeyRule p.expr →
      ¬ Folded p.expr → ¬ ListRule p.expr → ¬ Immediate p.expr → ¬ Fam.nameBinder p.expr →
      ¬ p.expr.IsGiven → ¬ Fam.project p.expr → StepStatic w A L.rows Cr Cost (keyedCost w) p)
    (p : Place) (reach : Reached w A p) (ne : ¬ p.IsElement)
    (ns : ¬ p.expr.IsSizeOf) (nk : ¬ KeyRule p.expr) (nf : ¬ Folded p.expr)
    (nl : ¬ ListRule p.expr) (ni : ¬ Immediate p.expr) (nb : ¬ Fam.nameBinder p.expr)
    (ng : ¬ p.expr.IsGiven) :
    StepStatic w A L.rows (projectCr Cr) (projectCost Cost) (keyedCost w) p := by
  by_cases rule : Fam.project p.expr
  · simp only [StepStatic,projectCr,projectCost,rule,↓reduceIte]
    obtain ⟨Ψ,e⟩ := p
    cases e <;> first | exact rule.elim | exact project_search H (reached_good reach)
  simpa only [StepStatic,projectCr,projectCost,rule,↓reduceIte] using other p reach ne ns nk nf nl ni nb ng rule

/-- Pass has at most one violation witness in addition to the explicit
parts. The general witness allowance also accommodates both condition bits. -/
theorem pass_width {a : ARec} {n : Nat} (rep : ARec.Rep w q a)
    (parts : a.rep.parts.lists.Nodup ∧ a.rep.parts.insts.Nodup ∧ a.rep.parts.other.Nodup)
    (cap : asWit w q ≤ 3 + n) : (witnesses w.ctx q a.rep .pass).length ≤ 1 + n := by
  unfold asWit at cap
  cases eq : a.rep with
  | single => simp [witnesses]
  | top p =>
    rw [eq] at parts
    rw [witnesses,List.length_cons,partOuts_length,partVals_length rep (.inl eq) parts]
    omega
  | plain f p =>
    rw [eq] at parts
    rw [witnesses,List.length_append,partOuts_length,partVals_length rep (.inr ⟨f,eq⟩) parts]
    cases f <;> simp <;> omega

theorem project_demand (hd : Demands w ⟨Φ,.project x l ds ty⟩ q) :
    q = ⟨Φ,x⟩ ∨ ∃ j D m, MayOut w ⟨Φ,x⟩ (.val (.inst j)) ∧
      w.ctx.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧
      q = ⟨j.frame l,m.expr⟩ := by
  have ng : ∀ k fb, Expr.project x l ds ty ≠ .given k fb := fun _ _ h => nomatch h
  cases read_class ng (own_of_nonGiven_demand ng hd) with
  | part hx =>
    cases List.mem_singleton.mp hx
    exact .inl rfl
  | member he hj defn hm =>
    cases he
    exact .inr ⟨_,_,_,hj,defn,hm,rfl⟩
  | pick hx => rcases hx with h | h | h <;> cases h
  | key hx => rcases hx with h | h <;> cases h
  | cond hb | body0 hb => cases hb
  | size he | «name» he | binder he | elem0 he | usize he => cases he

theorem project_reads {k : Cnt} (kid : CntOK w ⟨Φ,x⟩ k) :
    asDem w ⟨Φ,.project x l ds ty⟩ ≤ 1 + k.v := by
  have cap := member_atMost (w := w) (Φ := Φ) (e := .project x l ds ty) (K := fun _ => k)
    (fun i y hi _ => by
      have hy : y = x := by simpa [Expr.parts] using List.mem_of_getElem? hi
      subst y
      exact kid.toCntB)
  rw [show cMember (fun _ => k) (.project x l ds ty) = k.v by simp [cMember]] at cap
  refine AtMost.ncard (AtMost.of_or (AtMost.singleton ⟨Φ,x⟩) cap ?_)
  intro p h
  rcases project_demand h with eq | ⟨j,D,m,hj,hd,hm,eq⟩
  · exact .inl eq
  exact .inr ⟨x,l,ds,ty,j,D,m,rfl,hj,hd,hm,eq⟩


/-- A possible receiver pays for one declared member at this occurrence. -/
def ProjectCounts (w : World) (Φ : Ir.Frame) (x : Expr) (l : Nat) (k m : Cnt) : Prop :=
  CntOK w ⟨Φ,x⟩ k ∧ ∀ j, MayOut w ⟨Φ,x⟩ (.val (.inst j)) → ∀ D r,
    w.ctx.prog.definitions[j.definition]? = some D → D.member l = some r →
      CntOK w ⟨j.frame l,r.expr⟩ m

theorem counted_wit (F : FamWorld w A L) (good : GoodP w A q) {k : Cnt}
    (cnt : CntOK w q k) : asWit w q ≤ 3 + k.v := by
  by_cases size : q.expr.IsSizeOf
  · obtain ⟨Ψ,y⟩ := q
    obtain ⟨u,v,rfl⟩ := Rank.RKA.sizeOf_of (show y.IsSizeOf from size)
    exact Nat.add_le_add_left (AtMost.none (S := AsPartV w ⟨Ψ,.sizeOf u v⟩)
      (fun _ h => h.2.1 (sizeOf_val_rigid h.1)) k.v).ncard 3
  exact parts_wit F good size good (fun _ h => h.1) cnt

/-- A second branch requires a real receiver, so its width uses the member
count only when the operand count is positive. Both bounds also hold at a
partial memo that hides some or all of the members. -/
theorem project_nodes (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.project x l ds ty⟩)
    {k m : Cnt} (counts : ProjectCounts w Φ x l k m) :
    asT w ⟨Φ,.project x l ds ty⟩ .pass ≤ 5 + 2 * k.v + 2 * (k.v * m.v) ∧
    asWit w ⟨Φ,x⟩ ≤ 3 + k.v := by
  have operand := counted_wit F (F.ranked.project (reached_good reach)).1 counts.1
  let width := min m.v (k.v * m.v)
  have tail : ∀ M rs o, Step w.ctx M ⟨Φ,.project x l ds ty⟩ rs o →
      ∃ tl, rs = ⟨Φ,x⟩ :: tl ∧ tl.length ≤ 1 := fun _ _ _ step => project_read_tail step
  have ne : ¬ (⟨Φ,.project x l ds ty⟩ : Place).IsElement := by rintro ⟨_,h,-⟩; cases h
  have fam : TS.SearchFam (.project x l ds ty) := .inl (.inl trivial)
  have ns : ∀ a b, Expr.project x l ds ty ≠ .sizeOf a b := fun _ _ h => nomatch h
  have leaves : PassLeaves w ⟨Φ,.project x l ds ty⟩ ((1+k.v) * (1+width)) := by
    refine two_read_leaves reach ne fam ns tail (Nat.mul_pos (by omega) (by omega)) (by omega)
      (fun rep parts => pass_width rep parts operand) ?_
    intro p dem diff a rep parts
    obtain ⟨j,D,r,hj,hd,hm,rfl⟩ := (project_demand dem).resolve_left diff
    have cap := counted_wit F (reached_good (reached_demand reach dem)) (counts.2 j hj D r hd hm)
    obtain ⟨s,sub,bound⟩ := counts.1.v
    have pos := (Finset.card_pos.mpr ⟨j,sub j hj⟩).trans_le bound
    rw [show width = m.v from min_eq_left (Nat.le_mul_of_pos_left _ pos)]
    exact pass_width rep parts cap
  have tree := asT_two_reads reach ne fam ns tail leaves
  have one : width ≤ k.v * m.v := min_le_right _ _
  have many : k.v * width ≤ k.v * m.v := Nat.mul_le_mul_left _ (min_le_left _ _)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at tree
  exact ⟨by omega,operand⟩

end Lemma.Link.QueryTop
