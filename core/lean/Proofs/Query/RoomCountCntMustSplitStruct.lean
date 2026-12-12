module
public import Proofs.Query.RoomCountCntMustSplitSite

/-! Structural counting in a frame which may capture an original selection. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Link.QueryTop Lemma.Link.RoomQ CntS

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

/-- The selected binding and its creation frame travel with the receiver
to the lower-rank or row table of its member. -/
theorem mixed_project_member (hS : Setup c A L) {Φ : Frame} {p : Expr} {l : Nat}
    {ds : Finset Nat} {ty : Ty} {os : List (Nat × Nat)} {a X : Ann} {E : Room.Env} {ga : Prop}
    (S : Site (c.accepting A L) A Φ os (.project p l ds ty) a (SelectedBind (c.accepting A L) es))
    (made : HoldF (CWM (c.accepting A L) (c.widening A L) A) Φ)
    (ceiling : NotAbove a X) (env : BudgetEnv c A L es E Φ os X ga)
    (j : Instance) (hj : MayOut (c.accepting A L) ⟨Φ,p⟩ (.val (.inst j))) (D : Definition)
    (m : MemberDecl) (hd : c.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
    CntOK (c.accepting A L) ⟨j.frame l,m.expr⟩ (projCnt A E l ds a) := by
  have F := famW_accepting hS
  obtain ⟨Γ,ns,occ,typed⟩ := S.occ
  have gp := (F.ranked.project (S.good id)).1
  have gi := RKR.goodI_of (mayOutR F.hyp hj gp _ rfl)
  obtain ⟨held,madeI⟩ := ForceFrame.read_instance ⟨S.lg,made⟩ hS gp hj
  obtain ⟨jt,defs,ranks⟩ := project_member_rank F.hyp occ typed hj
  exact (env.project ceiling defs ranks gi jt held madeI hd hm).accepting

/-- Count a mixed frame in the requested mode. A positive map or product body
keeps its parent mode. At position zero its body uses the abstract count. -/
theorem mixed_structB (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) :
    ∀ fuel (mode : Bool) {e a E Φ os X ga}, SizeOf.sizeOf e < fuel →
      Site (c.accepting A L) A Φ os e a (SelectedBind (c.accepting A L) es) →
      HoldF (CWM (c.accepting A L) (c.widening A L) A) Φ →
      NotAbove a X → BudgetEnv c A L es E Φ os X ga →
      (ga ∨ Inner c.prog A Φ.instance.definition e a) →
      (mode = true → Concrete Φ) →
      ReadBudget (c.accepting A L) es ⟨Φ,e⟩ (cntB c.prog A L.rows mode E e a) := by
  let w := c.accepting A L
  let u := c.widening A L
  let F := famW_accepting hS
  have check := worldCheck_cwm (w' := u) (Demand.env_accepting hS) OutcomeChain.open_accepting (fun _ => rfl)
  intro fuel
  induction fuel with
  | zero => intro mode e a E Φ os X ga lt; omega
  | succ k ih =>
  intro mode e a E Φ os X ga size S made ceiling env inside concrete
  obtain ⟨Γ, ns, occ, typed⟩ := S.occ
  have ranked := occ.ranked hS.planned.haccepted.hranked
  let K := kidB c.prog A L.rows mode E e a
  have part (i : Nat) (p : Expr) (index : e.parts[i]? = some p) (ordinary : e.bodyOp? = none ∨ i = 0) :
      ReadBudget w es ⟨Φ,p⟩ (K i) := by
    have pair := part_mem F.hyp S index
    rw [show K i = _ from child_count index ordinary]
    exact ih mode (by have := sizeOf_part index; omega) (site_child F S index ordinary) made
      (CntS.Ranked.part_notAbove ranked pair ceiling) env (Or.inr (S.inner pair)) concrete
  have descend (bodyMode : Bool) {l b al ab t pos} (hb : e.bodyOp? = some (l,b)) (pa : a.parts = [al,ab])
      (site : Site w A (Φ.extend e t pos) ((al.rank,al.layer)::os) b ab (SelectedBind w es))
      (created : HoldF (CWM w u A) (Φ.extend e t pos)) :
      (bodyMode = true → Concrete (Φ.extend e t pos)) →
      ReadBudget w es ⟨Φ.extend e t pos,b⟩ (cntB c.prog A L.rows bodyMode (E.push (K 0)) b ab) := by
    have pair : (b,ab) ∈ e.parts.zip a.parts := by rw [Expr.parts_of_bodyOp hb,pa]; simp
    have sz := Expr.sizeOf_lt_of_mem_parts (List.of_mem_zip pair).1
    exact ih bodyMode (by omega) site created (CntS.Ranked.part_notAbove ranked pair ceiling)
      (env.push hb (fun _ => part 0 l (by rw [Expr.parts_of_bodyOp hb]; rfl) (Or.inr rfl)) t pos)
      (Or.inr (S.inner pair))
  have bodies {l b al ab} (hb : e.bodyOp? = some (l,b)) (pa : a.parts = [al,ab]) :
      (∀ v ts, MayOut w ⟨Φ,l⟩ (.val v) → v.asList? = some ts → ts.length ≤ al.length) ∧
      ∀ bodyMode t pos, BodyFrame w Φ l t pos → GoodP w A ⟨Φ.extend e t pos,b⟩ →
        (bodyMode = true → Concrete (Φ.extend e t pos)) →
        CntOK w ⟨Φ.extend e t pos,b⟩ (cntB c.prog A L.rows bodyMode (E.push (K 0)) b ab) := by
    obtain ⟨_, _, _, _, ht, _, _⟩ := ranked.body_inv hb pa
    have pl : PlaceTyW c.prog A ⟨Φ,l⟩ Φ.instance.definition Γ ns al :=
      ⟨(OccR.operand occ hb pa).toOcc,typed⟩
    refine ⟨fun v ts hv ls => (TS.valTyW_elems (TS.mayOut_ok F.hyp hv v rfl
      (TS.not_rigid_of_asList ls) _ Γ ns al pl _ ht) ls).1, ?_⟩
    intro bodyMode t pos bf good hc
    have orig := site_body_check worldCheck_selected F S hb pa bf good
    have madeSite := site_body_check check F (Site.mk S.occ S.gf made) hb pa bf good
    exact (descend bodyMode hb pa orig madeSite.lg hc).accepting
  have originalMap (l b t n) (eq : e = .map l b) (sel : SelectedEntry es Φ (.map l b) t (n+1))
      (he : HasEntry es ⟨Φ.extend (.map l b) t (n+1),b⟩) :
      CntOK w ⟨Φ.extend (.map l b) t (n+1),b⟩ (K 1) := by
    subst e
    obtain ⟨al, ab, pa⟩ := two_parts ranked.length_eq
    obtain ⟨site, held⟩ := selected_body_site hS hT S pa sel he
    have budget := descend mode rfl pa site held (fun h => concrete_extend (concrete h) (Nat.succ_ne_zero _))
    simpa [K, kidB, partB, Expr.parts, pa] using budget.accepting
  have nameBudget (l D m) (eq : e = .name l) (hd : c.prog.definitions[Φ.instance.definition]? = some D)
      (hm : D.member l = some m) : ReadBudget w es ⟨Φ.instance.frame l,m.expr⟩ (E.low E.d l) := by
    subst e
    have below := ranked.name_inv
    rw [env.d]
    apply env.nm l D m hd hm
    cases typed with | mk _ _ d => rw [d]; exact below_notAbove below ceiling
  have argBudget (l fb x Ψ) (eq : e = .given l fb) (hx : Φ.instance.argument l = some (.pending x Ψ)) :
      ReadBudget w es ⟨Ψ,x⟩ (E.arg E.d l) := by
    subst e
    obtain ⟨_, _, ha, _⟩ := infra.occGivenRoot w.ctx A L _ Γ ns l fb a F.hyp.setup occ.toOcc
    rw [env.d]
    exact env.arg (inside.resolve_right (inner_not_given hS)) l x Ψ hx (ha ▸ ceiling.rank_le)
  have projectTotal (p l ds ty j D m) (eq : e = .project p l ds ty)
      (op : Memo.ofEntries es ⟨Φ,p⟩ = some (.val (.inst j))) (hd : c.prog.definitions[j.definition]? = some D)
      (hm : D.member l = some m) (he : HasEntry es ⟨j.frame l,m.expr⟩) :
      ReadBudget w es ⟨j.frame l,m.expr⟩ (projCnt A E l ds a) := by
    subst e
    obtain ⟨r, mem, loc⟩ := BoundProof.hasEntry_of_memo op
    obtain ⟨i, index⟩ := List.mem_iff_getElem?.mp mem
    have val := Memo.ofEntries_of_mem hT.1.1 mem
    rw [loc, op] at val
    have hv := OutcomeChain.ReachHold.entries_mayOut_widening hS hT i r index
    rw [loc, ← Option.some.inj val] at hv
    obtain ⟨jt, defs, ranks⟩ := project_member_rank (famW_widening hS).hyp occ typed hv
    obtain ⟨g,f⟩ := entry_budget_frame hS hT he
    exact env.project ceiling defs ranks (goodF_instance g.inv.2) jt f.selected.instance' f.made.instance' hd hm
  have good := S.good
  rw [cntB_unfold]
  refine ⟨?_, recorded_budget hS hT K part originalMap nameBudget argBudget projectTotal,
    fun _ hj => recorded_operand hT K (fun i p ix h => part i p ix (Or.inl h)) nameBudget hj⟩
  have pc (i p) (ix : e.parts[i]? = some p) (ord : e.bodyOp? = none ∨ i = 0) := (part i p ix ord).accepting
  change CntOK w _ (cntNode c.prog A L.rows mode E e a K)
  cases e with
  | boolean | number | text | unit | prim | member | and | or | any | all | sum | unique =>
    exact cntOK_scalar F.hyp (good id) trivial trivial le_rfl le_rfl
  | self => exact cntOK_self F.hyp (good id)
  | apply => exact cntOK_apply F.hyp (good id)
  | violate => exact cntOK_violate le_rfl le_rfl
  | sizeOf => exact cntOK_sizeOf le_rfl le_rfl
  | range lo hi => exact cntOK_range F.hyp (good id) (pc 0 lo rfl (Or.inl rfl)) (pc 1 hi rfl (Or.inl rfl))
  | lower x => exact cntOK_bound F.hyp (good id) (Or.inl rfl) (pc 0 x rfl (Or.inl rfl))
  | upper x => exact cntOK_bound F.hyp (good id) (Or.inr rfl) (pc 0 x rfl (Or.inl rfl))
  | list xs ty => exact cntOK_list F (good id) K (fun i x h => pc i x h (Or.inl rfl))
  | append x y => exact cntOK_append F (good id) (pc 0 x rfl (Or.inl rfl)) (pc 1 y rfl (Or.inl rfl))
  | filter l _ | sort l _ _ | top l _ | index l =>
    exact cntOK_subOf F rfl (good id) (pc 0 l rfl (Or.inr rfl))
  | first l | last l | lookup l _ | find l _ =>
    exact cntOK_pick F rfl (good id) (pc 0 l rfl (Or.inr rfl))
  | choose d bs ty =>
    exact cntOK_choose F (good id) K (pc 0 d rfl (Or.inl rfl))
      (fun i b h => pc (2*i+2) b.2 (by rw [choose_parts,h]; rfl) (Or.inl rfl))
  | «name» l => exact cntOK_name F (good id) (fun D m hd hm => (nameBudget l D m rfl hd hm).accepting)
  | binder idx =>
    obtain ⟨i,bs,ow⟩ := Φ
    cases slot : bs[idx]? with
    | none => exact cntOK_binder_none F (good id) slot (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    | some s =>
      obtain ⟨⟨t,pos⟩,op⟩ := s
      have origin := S.lg.binds idx _ slot
      obtain ⟨l,b,hb⟩ : ∃ l b, op.bodyOp? = some (l,b) := by
        rcases origin with ⟨l,b,hb,_⟩ | ⟨l,b,hb,_⟩ <;> exact ⟨l,b,hb⟩
      have cap := env.ops idx t pos op l b slot hb (fun r hr => by
        have lower := ranked.binder_inv hr
        unfold NotAboveP
        unfold NotAbove at ceiling
        omega)
      exact binder_budget hS slot hb (good id) origin cap mode (fun h => concrete h _ (List.mem_of_getElem? slot))
  | given l fb =>
    cases fb with
    | none =>
      have cap := cntOK_given F (good id) (K₀ := Cnt.zero) L.rows (fun _ h => by cases h)
        (fun x Ψ hx => (argBudget _ _ x Ψ rfl hx).accepting) (fun _ h => by cases h)
      rw [← env.d] at cap
      exact cap
    | some f =>
      have cap := cntOK_given F (good id) L.rows
        (fun f' h => by cases h; exact pc 0 f rfl (Or.inl rfl))
        (fun x Ψ hx => (argBudget _ _ x Ψ rfl hx).accepting) (fun _ h => by cases h)
      rw [← env.d] at cap
      exact cap
  | project p l ds ty =>
    exact cntOK_project F (good id) (pc 0 p rfl (Or.inl rfl))
      (mixed_project_member hS S made ceiling env)
  | map l b | product l b =>
    obtain ⟨al,ab,pa⟩ := two_parts ranked.length_eq
    obtain ⟨len,body⟩ := bodies (l := l) (b := b) rfl pa
    have positive t j := body mode t (j+1)
    have zero t := body false t 0
    cases mode <;> first
      | simpa [K, cntNode, kidB, partB, Expr.parts, pa, Room.len] using cntOK_map2 F (good id) len
          (fun t j bf g => positive t j bf g (fun h => concrete_extend (concrete h) (Nat.succ_ne_zero _)))
          (fun t bf g => zero t bf g (fun h => by cases h))
      | simpa [K, cntNode, kidB, partB, Expr.parts, pa, Room.len] using cntOK_product F (good id)
          (pc 0 l rfl (Or.inr rfl)) len
          (fun t j bf g => positive t j bf g (fun h => concrete_extend (concrete h) (Nat.succ_ne_zero _)))
          (fun t bf g => zero t bf g (fun h => by cases h))

theorem mixed_struct (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) :
    ∀ fuel {e a E Φ os X ga}, SizeOf.sizeOf e < fuel →
      Site (c.accepting A L) A Φ os e a (SelectedBind (c.accepting A L) es) →
      HoldF (CWM (c.accepting A L) (c.widening A L) A) Φ →
      NotAbove a X → BudgetEnv c A L es E Φ os X ga →
      (ga ∨ Inner c.prog A Φ.instance.definition e a) →
      ReadBudget (c.accepting A L) es ⟨Φ,e⟩ (cnt c.prog A L.rows E e a) :=
  fun fuel _ _ _ _ _ _ _ size site made ceiling env inside =>
    mixed_structB hS hT fuel false size site made ceiling env inside (fun h => by cases h)

end Lemma.Link.RoomCount.MustSplit
