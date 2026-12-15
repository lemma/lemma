module
public import Proofs.Query.RoomLedgerListStep

/-! A Pass search at either end has a single operand witness. Its only possible
second branch reads a pending element. The element instances bound that branch
even when the operand's full demand set includes many more places. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.OutcomeReach Lemma.Ir.Demand
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.QueryAStep
  Lemma.Link.QuerySearch Lemma.Link.QueryLists Lemma.Link.RoomCount.CntS

variable {w : World} {A : Annotations} {L : Limits} {Φ : Ir.Frame} {l : Expr}
  {first : Bool} {q : Place} {n : Nat}

theorem end_demand (hd : Demands w ⟨Φ,endX first l⟩ q) :
    q = ⟨Φ,l⟩ ∨ q ∈ ElemPl w ⟨Φ,l⟩ := by
  have ng := endX_notGiven first l
  cases read_class ng (own_of_nonGiven_demand ng hd) with
  | part hx =>
    rw [show readParts (endX first l) = [l] by cases first <;> rfl] at hx
    cases List.mem_singleton.mp hx
    exact .inl rfl
  | pick hx ht hσ =>
    have part := (pick_part hx).1
    rw [show (endX first l).parts[0]? = some l by cases first <;> rfl] at part
    cases part
    exact .inr (thunk_reads_elemPl ht hσ)
  | key hx => rcases hx with h|h <;> cases first <;> cases h
  | cond hb | body0 hb => rw [endX_bodyOp] at hb; cases hb
  | size he | «name» he | binder he | member he | elem0 he | usize he =>
    cases first <;> cases he

theorem end_types (F : FamWorld w A L) (good : GoodP w A ⟨Φ,endX first l⟩) :
    (∀ v, MayOut w ⟨Φ,l⟩ (.val v) → v.Rigid ∨ v.IsListLike) ∧
    (∀ t, ElemFrom w ⟨Φ,l⟩ t → ∀ v, ForceOut w t (.val v) → ¬ v.Rigid → ∃ j, v = .inst j) := by
  obtain ⟨d,Γ,ns,a,site⟩ := good_placeTyW good
  obtain ⟨T,ty⟩ := TS.typedP_of F.hyp site (by cases first <;> simp [endX,Expr.IsSizeOf])
  obtain ⟨pa,pl,op⟩ := TS.picks_operand F.hyp (endX_picks first l) site
  constructor
  · intro v may
    by_cases nr : v.Rigid
    · exact .inl nr
    have lt : ∃ E, Typed w.ctx.prog Γ l (.list E) := by
      cases first <;> cases ty <;> exact ⟨_,by assumption⟩
    obtain ⟨E,hl⟩ := lt
    cases TS.mayOut_ok F.hyp may v rfl nr d Γ ns pa pl _ hl <;> exact Or.inr ⟨_,rfl⟩
  · intro t ht v force nr
    obtain ⟨U,hu,E,_,elem⟩ := op T ty
    have th := elem t (TS.elemFrom_ok F.hyp ht d Γ ns pa pl U hu)
    obtain ⟨j,eq,-⟩ := TS.valTyW_elem_inst (TS.forceOut_ok F.hyp force v rfl nr Φ _ _ th) nr
    exact ⟨_,eq⟩

theorem end_wit (F : FamWorld w A L) (good : GoodP w A ⟨Φ,endX first l⟩)
    (cnt : AtMost (ElemInst w ⟨Φ,l⟩) n) :
    asWit w ⟨Φ,l⟩ ≤ 4 ∧ ∀ q, Demands w ⟨Φ,endX first l⟩ q → asWit w q ≤ 4+n := by
  have types := end_types F good
  have ok := (F.ranked.operand good (.inr (.inl (endX_picks first l)))).1
  have unique : AtMost (AsPartV w ⟨Φ,l⟩) 1 := by
    refine AtMost.sub_one fun x hx y hy => Outcome.val.inj (pinned F ok ?_ hx.1 hy.1)
    exact fun top => hx.2.2 ⟨top,(types.1 x hx.1).resolve_left hx.2.1⟩
  have small : asWit w ⟨Φ,l⟩ ≤ 4 := Nat.add_le_add_left unique.ncard 3
  refine ⟨small,fun q hd => ?_⟩
  rcases end_demand hd with rfl | elem
  · omega
  have members : AtMost (AsPartV w q) n := by
    obtain ⟨s,sub,bound⟩ := cnt
    refine ⟨s.image Value.inst,fun v hv => ?_,Finset.card_image_le.trans bound⟩
    obtain ⟨j,rfl⟩ := types.2 _ elem v (.pending hv.1) hv.2.1
    exact Finset.mem_image.mpr ⟨j,sub j ⟨_,elem,.pending hv.1⟩,rfl⟩
  exact Nat.add_le_add (by decide) members.ncard

/-- After the operand witness, any further branch is at a different demanded
place. A missing record or an empty witness list stops at the current node. -/
theorem two_read_leaves {π operand : Place} {roots width : Nat}
    (reach : Reached w A π) (ne : ¬ π.IsElement) (fam : TS.SearchFam π.expr)
    (ns : ∀ m u, π.expr ≠ .sizeOf m u)
    (tail : ∀ M rs o, Step w.ctx M π rs o → ∃ tl, rs = operand :: tl ∧ tl.length ≤ 1)
    (positive : 0 < roots * width) (hw : 0 < width)
    (root : ∀ {a : ARec}, ARec.Rep w operand a →
      (a.rep.parts.lists.Nodup ∧ a.rep.parts.insts.Nodup ∧ a.rep.parts.other.Nodup) →
      (witnesses w.ctx operand a.rep .pass).length ≤ roots)
    (second : ∀ p, Demands w π p → p ≠ operand → ∀ {a : ARec}, ARec.Rep w p a →
      (a.rep.parts.lists.Nodup ∧ a.rep.parts.insts.Nodup ∧ a.rep.parts.other.Nodup) →
      (witnesses w.ctx p a.rep .pass).length ≤ width) :
    PassLeaves w π (roots * width) := by
  rintro R gs ⟨-,rep,dem,parts⟩
  obtain ⟨_,H,-,hW⟩ := QueryAStep.reached_hyp reach
  let K := SK w.ctx R gs .pass π
  have ht : SearchTotal w.ctx π K [] := searchTotal_witnesses H
    (qWorld_rowsFixed hW) rep (fun q hq => reached_good (reached_demand reach (dem q hq)))
    (reached_good reach) ne fam (fun h => nomatch h) (fun m u he => (ns m u he).elim)
  change leafCount K [] gs.length ≤ _
  cases gs.length with
  | zero => simp only [leafCount]; omega
  | succ d =>
    cases hk : K [] with
    | leaf => rw [leafCount_leaf (by rw [hk]; trivial)]; omega
    | branch q ws =>
      obtain ⟨need,hq,hws,-⟩ := kindOf_branch hk
      obtain ⟨M,rs,o,-,step,miss⟩ := stepRes_need need (ht [] (.nil []))
      obtain ⟨tl,rfl,-⟩ := tail M rs o step
      have eq : operand = q := by simpa [firstMissing,nodeEntries,Memo.ofEntries] using miss
      subst q
      have one := root (rep _ hq) (parts _ hq)
      rw [← hws] at one
      have reads : ∀ M rs o, Step w.ctx M π rs o → rs.length ≤ 2 := by
        intro M rs o hs
        obtain ⟨tl,rfl,le⟩ := tail M rs o hs
        simpa using le
      have grand := grandchildren_leaf_of_reads ht reads hk
      have child : ∀ i < ws.length, leafCount K [⟨operand,ws,i⟩] d ≤ width := by
        intro i hi
        cases d with
        | zero => simp only [leafCount]; omega
        | succ d =>
          cases hc : K [⟨operand,ws,i⟩] with
          | leaf => rw [leafCount_leaf (by rw [hc]; trivial)]; omega
          | branch p vs =>
            obtain ⟨needP,hp,hvs,-⟩ := kindOf_branch hc
            have different : p ≠ operand := by
              rintro rfl
              obtain ⟨M,rs,o,ext,step,dim⟩ := ht _ (reach_snoc (.nil [] : Reach K []) hk hi)
              have none := (need_read_of_extension ext step dim needP).2
              simp [nodeEntries,chosenE,List.getElem?_eq_getElem hi,Memo.ofEntries] at none
            have size : vs.length ≤ width := by
              rw [hvs]
              exact second p (dem p hp) different (rep p hp) (parts p hp)
            simp only [leafCount,hc,List.cons_append,List.nil_append,K]
            rw [sumBelow_congr (g' := fun _ => 1) (fun j hj => leafCount_leaf (grand i hi p vs hc j hj) d)]
            exact (sumBelow_le_mul (g := fun _ => 1) (B := 1) (fun _ => le_rfl) vs.length).trans (by omega)
      simp only [leafCount,hk,List.nil_append]
      exact (sumBelow_le_of_le (g' := fun _ => width) child).trans
        ((sumBelow_le_mul (fun _ => le_rfl) ws.length).trans (Nat.mul_le_mul_right width one))

theorem end_nodes (F : FamWorld w A L) (reach : Reached w A ⟨Φ,endX first l⟩)
    (cnt : AtMost (ElemInst w ⟨Φ,l⟩) n) :
    asT w ⟨Φ,endX first l⟩ .pass ≤ 9+n ∧ asWit w ⟨Φ,l⟩ ≤ 4 := by
  have good := reached_good reach
  obtain ⟨small,bound⟩ := end_wit F good cnt
  have fam : TS.SearchFam (endX first l) := by
    cases first
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨l,rfl⟩))
  have ns : ∀ m u, endX first l ≠ .sizeOf m u := by intros m u h; cases first <;> cases h
  have tail : ∀ M rs o, Step w.ctx M ⟨Φ,endX first l⟩ rs o →
      ∃ tl, rs = ⟨Φ,l⟩ :: tl ∧ tl.length ≤ 1 := by
    rw [show endX first l = Lists.endExpr first l by cases first <;> rfl]
    exact fun _ _ _ => end_read_tail first
  refine ⟨(asT_two_reads (cap := 4+n) reach end_notElement fam ns tail ?_).trans (by omega),small⟩
  rw [← Nat.one_mul (4+n)]
  refine two_read_leaves reach end_notElement fam ns tail (by omega) (by omega) ?_
    (fun p dem _ {_} rep parts => (witnesses_le_asWit rep parts w.ctx .pass).trans (bound p dem))
  intro a rep parts
  have ok := (F.ranked.operand good (.inr (.inl (endX_picks first l)))).1
  exact pass_wit_le_one rep (partOuts_nodup_of_rec rep parts)
    (fun nt _ _ => pinned F ok nt) (fun _ => (end_types F good).1)

end Lemma.Link.QueryTop
