module
public import Proofs.Query.QueryAStepEwNode
public import Proofs.Query.RustAStepPlanned

/-! The search with the list fixed is a single path. Each branch supplies a
previously missing element place. A completed step can occur only at the end. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.Demand Lemma.Link.QuerySearch Lemma.Link.QueryLists

variable {w : World} {A : Annotations} {LL : Limits} {Φ : Ir.Frame} {x l e : Expr}
  {v : Value} {ts : List Ir.Thunk} {R : Place → ARec} {gs : List Place} {fs : List LFrame}
  {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
  {limit : Usize} {rr : eval.query.astep.ReadReps}

theorem ew_given (hw : QWorld w A) (hx : EwX x l e)
    (pin : ∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (nd : gs.Nodup) (dem : ∀ r ∈ gs, Demands w ⟨Φ,x⟩ r) :
    gs.length ≤ ts.length + 1 := by
  have closed := ew_closed pin
  have reads := (ew_exact hx pin hv (fun h => closed (qWorld_fix hw _ h))).2
  have body : x.bodyOp? = some (l,e) := by
    rcases hx with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl <;> rfl
  rw [← elementPlaces_length (Φ := Φ) (cond := e) x ts, ← List.length_cons (a := (⟨Φ,l⟩ : Place))]
  apply nd.length_le_of_subset
  intro r hr
  cases dem r hr with
  | unit u =>
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := u
    rcases hx with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl <;> cases eq
  | read h =>
    cases h with
    | step hs valid mem => exact List.mem_cons.mpr ((reads _).mp ⟨_,_,_,hs,valid,mem⟩).2
    | listOf hb =>
      cases hb.symm.trans body
      exact List.mem_cons_self
    | body hb out present =>
      cases hb.symm.trans body
      exact (closed ⟨_,out,present⟩).elim
    | pick hp => rcases hx with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl <;> cases hp
    | keyElem hk | keyPlace hk =>
      rcases hk with rfl | rfl <;> rcases hx with h | ⟨_,h⟩ | ⟨_,h⟩ | h <;> cases h
    | element | supplied => rcases hx with h | ⟨_,h⟩ | ⟨_,h⟩ | h <;> cases h

noncomputable abbrev ewTree (c : Ctx) (R : Place → ARec) (gs : List Place)
    (Φ : Ir.Frame) (x l : Expr) (v : Value) :=
  SKF c R gs .values ⟨Φ,x⟩ (ewF ⟨Φ,l⟩ v)

theorem ew_need (hx : EwX x l e) (hv : v.asList? = some ts)
    (total : SearchTotal w.ctx ⟨Φ,x⟩ (ewTree w.ctx R gs Φ x l v) (ewF ⟨Φ,l⟩ v))
    (hr : Reach (ewTree w.ctx R gs Φ x l v) fs) {q : Place}
    (need : stepRes w.ctx ⟨Φ,x⟩ (nodeEntries (ewF ⟨Φ,l⟩ v) fs) = .need q) :
    q ∈ elementPlaces x Φ ts e ∧ Memo.ofEntries (nodeEntries (ewF ⟨Φ,l⟩ v) fs) q = none := by
  obtain ⟨M,rs,o,ext,step,miss⟩ := stepRes_need need (total fs hr)
  obtain ⟨rfl,-⟩ := (ew_step hx hv (extOf_ewF.mp (extOf_prefix ext)) _ _).mp step
  obtain ⟨mem,none⟩ := firstMissing_some miss
  rcases List.mem_cons.mp mem with rfl | h
  · have := node_none_fixed none
    simp [ofEntries_ewF] at this
  exact ⟨h,none⟩

/-- On the values path a non-Top record supplies at most one choice.
Use the distinct physical parts of the record, including non-rigid values. -/
theorem values_unary (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    {q : Place} (hq : q ∈ gs) (nt : (R q).rep.isTop = false) :
    (witnesses w.ctx q (R q).rep .values).length ≤ 1 := by
  obtain ⟨r,rep⟩ := repRep_of_mem E.hrr hq
  have one := witnesses_le_one (E.hA q hq) (repRep_parts_nodup E.hw rep)
    (pinned_of_notTop E.hW E.hA E.hg hq nt) nt w.ctx
  generalize (R q).rep = a at one ⊢
  cases a with
  | single => simp [witnesses]
  | top p => simp only [witnesses, List.length_cons] at one ⊢; omega
  | plain f p =>
    cases f <;> simp only [witnesses, List.length_cons, List.length_append, Bool.false_eq_true,
      ↓reduceIte, List.length_nil] at one ⊢ <;> omega

theorem ew_unary (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hx : EwX x l e) (hv : v.asList? = some ts)
    (total : SearchTotal w.ctx ⟨Φ,x⟩ (ewTree w.ctx R gs Φ x l v) (ewF ⟨Φ,l⟩ v))
    (run : EwRuns gs R (elementPlaces x Φ ts e))
    (hr : Reach (ewTree w.ctx R gs Φ x l v) fs) {q : Place} {ws : List Outcome}
    (branch : ewTree w.ctx R gs Φ x l v fs = .branch q ws) : ws.length ≤ 1 := by
  obtain ⟨need,hq,rfl,-⟩ := kindOf_branch branch
  have mem := (ew_need hx hv total hr need).1
  have nt := fold_notTop run.2.2.1 q mem
  exact values_unary E hq nt

/-- Count the missing positions of the fixed list, independently of other
entries in the supplied table. -/
theorem ew_nodes (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hx : EwX x l e) (hv : v.asList? = some ts)
    (total : SearchTotal w.ctx ⟨Φ,x⟩ (ewTree w.ctx R gs Φ x l v) (ewF ⟨Φ,l⟩ v))
    (run : EwRuns gs R (elementPlaces x Φ ts e)) :
    tsize (ewTree w.ctx R gs Φ x l v) [] gs.length ≤ ts.length + 1 := by
  let K := ewTree w.ctx R gs Φ x l v
  let F := ewF ⟨Φ,l⟩ v
  let ps := elementPlaces x Φ ts e
  let missing := fun fs => ps.countP fun r => (Memo.ofEntries (nodeEntries F fs) r).isNone
  have bound (h : Nat) (fs : List LFrame) (hr : Reach K fs) :
      tsize K fs h ≤ missing fs + 1 := by
    induction h generalizing fs with
    | zero => simp [tsize]
    | succ h ih =>
      cases k : K fs with
      | leaf => simp [tsize,k]
      | branch q ws =>
        have one := ew_unary E hx hv total run hr k
        obtain ⟨need,_,_,ne⟩ := kindOf_branch k
        obtain ⟨mem,none⟩ := ew_need hx hv total hr need
        have len : ws.length = 1 := by have := List.length_pos_of_ne_nil ne; omega
        have pos : 0 < ws.length := by omega
        let child := fs ++ [⟨q,ws,0⟩]
        have less : missing child < missing fs := by
          have eq := nodeEntries_snoc F fs (q := q) (List.getElem?_eq_getElem pos)
          unfold missing
          dsimp only [child]
          rw [eq]
          refine countP_lt (fun r _ h => ?_) ⟨q,mem,by exact Option.isNone_iff_eq_none.mpr none,?_⟩
          · simp only [Option.isNone_iff_eq_none] at h ⊢
            by_contra hn
            obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp hn
            have old := ofEntries_append_some (new := [⟨q,ws[0],[]⟩]) hu
            rw [h] at old
            cases old
          · have new := ofEntries_snoc_new (l := nodeEntries F fs) (e := ⟨q,ws[0],[]⟩) none
            simp only at new
            simp [new]
        have sub := ih child (reach_snoc hr k pos)
        rw [tsize_branch k,len]
        simp only [sumBelow,Nat.zero_add]
        change 1 + tsize K child h ≤ _
        omega
  have m : missing [] ≤ ps.length := List.countP_le_length
  rw [show ps.length = ts.length from elementPlaces_length ..] at m
  exact (bound gs.length [] (.nil _)).trans (Nat.succ_le_succ m)

theorem unary_leaf_last {K : List LFrame → TNode Place Outcome Lbl}
    (one : ∀ fs q ws, Reach K fs → K fs = .branch q ws → ws.length ≤ 1)
    {pre : List LFrame} (root : Reach K pre) (path : ReachFrom K pre fs)
    (leaf : (K (pre ++ fs)).IsLeaf) (h : Nat) :
    tsize K pre h ≤ rankR K pre h fs + 1 := by
  induction path generalizing h with
  | nil pre =>
    rw [List.append_nil] at leaf
    simp [tsize_leaf leaf,rankR]
  | @cons pre f fs k lt tail ih =>
    cases h with
    | zero => simp [tsize]
    | succ h =>
      have len := one _ _ _ root k
      have idx : f.t = 0 := by omega
      have eq : f.ws.length = 1 := by omega
      have sub := ih (reach_snoc root k lt) (by simpa using leaf) h
      rw [tsize_branch k,eq]
      simp only [rankR,idx,sumBelow,Nat.zero_add,Nat.add_sub_cancel]
      rw [show (⟨f.p,f.ws,0⟩ : LFrame) = f by rw [← idx]]
      omega

end Lemma.Link.QueryAStep
