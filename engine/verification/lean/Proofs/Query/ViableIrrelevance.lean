module
public import Proofs.Query.ViableDemand
public import Proofs.QueryIrrelevance
public import Proofs.TypeSound.F_Keyed

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π ρ : Place}
  {Φ : Frame} {test body d : Expr} {ty : Ty} {es ts : List Entry}

private theorem choice_frame {w : World} {bs : List (Expr × Expr)}
    (read : MayRead' w ⟨Φ,.choose d bs ty⟩ ρ) : ρ.frame = Φ := by
  cases read with
  | step step _ mem =>
    cases step with
    | step s =>
      cases s with
      | choose choice => exact QuerySimStepBasic.chooses_frames choice _ mem
    | keys eq => simp at eq
  | listOf h | body h => simp [Expr.bodyOp?] at h
  | pick h => simp [Expr.picksFrom?] at h
  | keyElem h | keyPlace h => simp at h

theorem choice_read {bs : List (Expr × Expr)} (setup : Setup c A)
    (read : MayRead' c.answerWorld ⟨Φ,.choose d bs ty⟩ ρ) :
    MayRead' (c.widening A) ⟨Φ,.choose d bs ty⟩ ρ := by
  have ext := QueryTheorems.extends_refl c
  obtain ⟨σ,rel,sim⟩ := sim_mayRead (SimWorlds.answer setup setup ext)
    (simNoFallback_widening c A) read (simAgree_answer setup ext _) (simOkS_answer _)
    (PRel.refl _ _)
  have same : ρ = σ := by
    have frames := (choice_frame read).trans (choice_frame sim).symm
    have expr := rel.1
    cases ρ
    cases σ
    congr
  exact same.symm ▸ sim

private theorem choice_prior {bs : List (Expr × Expr)} (setup : Setup c A)
    (valid : Setup t A) (ext : Extends c t)
    (read : MayRead' (t.widening A) ⟨Φ,.choose d bs ty⟩ ρ) :
    MayRead' (c.widening A) ⟨Φ,.choose d bs ty⟩ ρ := by
  obtain ⟨σ,rel,sim⟩ := sim_mayRead (SimWorlds.widening setup valid ext)
    (simNoFallback_widening c A) read (simAgree_widening valid ext _)
    (simOkS_widening setup valid ext _) (PRel.refl _ _)
  have same : ρ = σ := by
    have frames := (choice_frame read).trans (choice_frame sim).symm
    have expr := rel.1
    cases ρ
    cases σ
    congr
  exact same.symm ▸ sim

theorem SelectedDemand.viable {k : Key} (need : SelectedDemand c A π k) :
    ViableDemand c A π k := by
  refine ⟨need.1.1,need.2.1,?_⟩
  intro Ψ fallback guard arm result eq
  exact (need.2.2 Ψ fallback guard arm result eq).imp And.left fun arms =>
    arms.imp (And.imp_left And.left) (And.imp_left And.left)

theorem SelectedDemand.shrinks {k : Key} (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (need : SelectedDemand t A π k) : SelectedDemand c A π k := by
  have base := need.viable.shrinks setup valid ext
  refine ⟨⟨base.1,.inl rfl⟩,base.2.1,?_⟩
  intro Ψ fallback guard arm result eq
  subst π
  unfold SelectedDemand ViableSources at need
  rw [Ctx.accepting_congr ext.1 ext.2.1 ext.2.2.1] at need
  have keep : ∀ p : Place, SourceDemand t A p k ∧
      (p = ⟨Ψ,.choose fallback [(guard,arm)] result⟩ ∨
        MayRead' (t.widening A) ⟨Ψ,.choose fallback [(guard,arm)] result⟩ p) →
      SourceDemand c A p k ∧ (p = ⟨Ψ,.choose fallback [(guard,arm)] result⟩ ∨
        MayRead' (c.widening A) ⟨Ψ,.choose fallback [(guard,arm)] result⟩ p) :=
    fun p h => ⟨QueryTheorems.needed_shrinks setup valid ext p k h.1,
      h.2.imp_right (choice_prior setup valid ext)⟩
  exact (need.2.2 Ψ fallback guard arm result rfl).imp (keep _) fun arms =>
    arms.imp (And.imp_left (keep _)) (And.imp_left (keep _))

theorem SemanticNeeded.selected {k : Key} (setup : Setup c A)
    (need : SemanticNeeded c A π k) : SelectedDemand c A π k := by
  have base := need.viable setup
  refine ⟨⟨base.1,.inl rfl⟩,base.2.1,?_⟩
  rintro Ψ fallback guard arm result rfl
  let root : Place := ⟨Ψ,.choose fallback [(guard,arm)] result⟩
  let F := fun p => SourceDemand c A p k ∧ (p = root ∨ MayRead' (c.widening A) root p)
  have pick := need.choose_using (F := F) setup (by
    intro r entries i e p ext valid total get loc mem source
    have read := (QueryIrrelevance.answer_sound valid total i e get).2 p mem
    rw [loc] at read
    exact ⟨source,.inr (choice_prior setup valid ext (choice_read valid read))⟩)
  exact pick.imp_right fun arms =>
    arms.imp (fun h => ⟨h.1,Classical.byContradiction (fun n => h.2
      (noCompletion_of_impossible n))⟩)
      (fun h => ⟨h.1,Classical.byContradiction (fun n => h.2
      (noCompletion_of_impossible n))⟩)

theorem known_read {k : Key} (read : MayRead' (c.widening A) π ρ)
    (known : Known c A ρ k) : Known c A π k := by
  obtain ⟨⟨p,j,path,consult,matchKey⟩,supplied⟩ := known
  refine ⟨⟨p,j,?_,consult,matchKey⟩,supplied⟩
  clear consult
  induction path with
  | here => exact .read .here read
  | read _ next ih => exact .read ih next

private theorem impossible_value {e : Entry} (setup : Setup t A) (law : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (mem : e ∈ ts) (eq : e.place = π) (no : ¬ CanValue (c.accepting A).ctx A π) :
    e.outcome.value? = none := by
  rw [← Ctx.accepting_congr hp hd ha] at no
  exact FKeyed.noValue_value? fun v value =>
    noCompletion_of_impossible no t (QueryTheorems.extends_refl t)
      ⟨setup,rfl,rfl,rfl,ts,law,e,mem,eq,v,value⟩

private theorem same_choice {M N : Memo} {rs ss : List Place} {o u : Outcome}
    (left : Chooses M Φ [(test,body)] d rs o)
    (right : Chooses N Φ [(test,body)] d ss u)
    (guard : ∀ a b, M ⟨Φ,test⟩ = some a → N ⟨Φ,test⟩ = some b →
      (⟨Φ,test⟩ : Place) ∈ rs → b = a)
    (arm : ∀ x, x = body ∨ x = d → M ⟨Φ,x⟩ = some o → N ⟨Φ,x⟩ = some u →
      (⟨Φ,x⟩ : Place) ∈ rs → u.value? = o.value?) :
    u.value? = o.value? := by
  cases left with
  | isTrue l a =>
    cases right with
    | isTrue r b => exact arm _ (.inl rfl) a b (by simp)
    | isFalse r => cases guard _ _ l r List.mem_cons_self
    | other r no => exact absurd (guard _ _ l r List.mem_cons_self) (no _)
  | isFalse l rest =>
    cases right with
    | isTrue r => cases guard _ _ l r List.mem_cons_self
    | isFalse r other =>
      cases rest with
      | default a =>
        cases other with
        | default b => exact arm _ (.inr rfl) a b (by simp)
    | other r no => exact absurd (guard _ _ l r List.mem_cons_self) (no _)
  | other l no =>
    cases right with
    | isTrue r | isFalse r => exact absurd (guard _ _ l r List.mem_cons_self).symm (no _)
    | other r => exact congrArg Outcome.value? (guard _ _ l r List.mem_cons_self)

/-- A viability test can discard a root or a direct arm only if its
failure ensures equal observed values under the stated agreement. -/
theorem irrelevance_of_selection {e f : Entry}
    (canReturn : Place → Prop) (demanded : Key → Prop)
    (setup : Setup c A) (valid : Setup t A) (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (ordinary : ∀ k, canReturn e.place → SourceDemand c A e.place k →
      (¬ ∃ Φ d test body ty, e.place = ⟨Φ,.choose d [(test,body)] ty⟩) → demanded k)
    (choice : ∀ {Φ d test body ty x k}, e.place = ⟨Φ,.choose d [(test,body)] ty⟩ →
      canReturn e.place → MayRead' (c.widening A) e.place ⟨Φ,x⟩ →
      SourceDemand c A ⟨Φ,x⟩ k →
      (x = test ∨ ((x = body ∨ x = d) ∧ canReturn ⟨Φ,x⟩)) →
      SourceDemand c A e.place k → demanded k)
    (blocked : ∀ y ∈ es, ∀ z ∈ ts, y.place = z.place →
      (y.place = e.place ∨ MayRead' (c.widening A) e.place y.place) →
      ¬ canReturn y.place → z.outcome.value? = y.outcome.value?)
    (agree : ∀ k, demanded k ∨ Known c A e.place k → t.req k = c.req k) :
    f.outcome.value? = e.outcome.value? := by
  by_cases can : canReturn e.place
  case neg =>
    exact blocked e entry f other eq (Or.inl rfl) can
  by_cases full : ∀ k, SourceDemand c A e.place k → demanded k
  · exact Lemma.Ir.irrelevance c t A es ts setup valid law total hp hd ha e entry f other eq
      (fun k h => agree k (h.imp_left (full k)))
  obtain ⟨k,fail⟩ := not_forall.mp full
  obtain ⟨demand,excluded⟩ := Classical.not_imp.mp fail
  have pending : MayBePresent (c.widening A) e.place := by
    obtain ⟨_,_,p,_⟩ := demand
    exact p.head
  have singleton : ∃ Φ d test body ty, e.place = ⟨Φ,.choose d [(test,body)] ty⟩ := by
    by_contra absent
    exact excluded (ordinary k can demand absent)
  obtain ⟨Φ,d,test,body,ty,loc⟩ := singleton
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp entry
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp other
  have readEq : ∀ x a b, Memo.ofEntries (es.take i) ⟨Φ,x⟩ = some a →
      Memo.ofEntries (ts.take j) ⟨Φ,x⟩ = some b →
      (⟨Φ,x⟩ : Place) ∈ e.reads →
      (x = test ∨ ((x = body ∨ x = d) ∧ canReturn ⟨Φ,x⟩)) →
      b = a := by
    intro x a b left right mem allowed
    have read := (QueryIrrelevance.answer_sound setup law i e hi).2 _ mem
    rw [loc] at read
    have widened := choice_read setup read
    rw [← loc] at widened
    obtain ⟨n,y,_,hy,py,oy⟩ := Memo.ofEntries_take left
    obtain ⟨m,z,_,hz,pz,oz⟩ := Memo.ofEntries_take right
    rw [← oy,← oz]
    apply explanation_irrelevance c t A es ts setup valid law total hp hd ha y
      (List.mem_of_getElem? hy) z (List.mem_of_getElem? hz) (py.trans pz.symm)
    rw [py]
    intro key h
    apply agree
    rcases h with source | known
    · left
      apply choice loc can widened source allowed
      obtain ⟨Ψ,l,path,rest⟩ := source
      exact ⟨Ψ,l,path.cons pending widened,rest⟩
    · exact .inr (known_read widened known)
  have left := law.1.2 i e hi
  have right := total.1.2 j f hj
  rw [loc] at left
  rw [← eq,loc] at right
  generalize readList : e.reads = rs at left readEq
  generalize f.reads = ss at right
  cases left with
  | choose a =>
    cases right with
    | choose b =>
      rw [List.reverse_singleton] at a b
      refine same_choice a b (fun x y l r mem => readEq _ x y l r mem (.inl rfl)) ?_
      intro x arm l r mem
      by_cases possible : canReturn ⟨Φ,x⟩
      · exact congrArg Outcome.value? (readEq _ _ _ l r mem (.inr ⟨arm,possible⟩))
      obtain ⟨n,y,_,hy,py,oy⟩ := Memo.ofEntries_take l
      obtain ⟨m,z,_,hz,pz,oz⟩ := Memo.ofEntries_take r
      rw [← oy,← oz]
      apply blocked y (List.mem_of_getElem? hy) z (List.mem_of_getElem? hz)
        (py.trans pz.symm) _ (py.symm ▸ possible)
      right
      rw [py]
      have read := (QueryIrrelevance.answer_sound setup law i e hi).2
      rw [loc,readList] at read
      rw [loc]
      exact choice_read setup (read _ (by assumption))

/-- Agreement on viable inputs and known evidence preserves the value.
A selected but impossible arm may have different ordered sources. -/
theorem SelectedDemand.irrelevance {e f : Entry}
    (setup : Setup c A) (valid : Setup t A) (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (agree : ∀ k, SelectedDemand c A e.place k ∨ Known c A e.place k → t.req k = c.req k) :
    f.outcome.value? = e.outcome.value? := by
  refine irrelevance_of_selection (CanValue (c.accepting A).ctx A)
    (SelectedDemand c A e.place) setup valid law total hp hd ha entry other eq ?_ ?_ ?_ agree
  · intro k can demand absent
    exact ⟨⟨demand,.inl rfl⟩,can,fun Φ d test body ty loc =>
      (absent ⟨Φ,d,test,body,ty,loc⟩).elim⟩
  · intro Φ d test body ty x key loc can widened source allowed demand
    refine ⟨⟨demand,.inl rfl⟩,can,?_⟩
    rw [loc] at widened ⊢
    rintro Ψ fallback guard arm result same
    cases same
    rcases allowed with rfl | ⟨rfl | rfl,possible⟩
    · exact .inl ⟨source,.inr widened⟩
    · exact .inr (.inl ⟨⟨source,.inr widened⟩,possible⟩)
    · exact .inr (.inr ⟨⟨source,.inr widened⟩,possible⟩)
  · intro y hy z hz loc _ blocked
    rw [impossible_value valid total hp hd ha hz loc.symm blocked,
      impossible_value setup law rfl rfl rfl hy rfl blocked]

theorem ViableDemand.irrelevance {e f : Entry}
    (setup : Setup c A) (valid : Setup t A) (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (agree : ∀ k, ViableDemand c A e.place k ∨ Known c A e.place k → t.req k = c.req k) :
    f.outcome.value? = e.outcome.value? := by
  exact SelectedDemand.irrelevance setup valid law total hp hd ha entry other eq
    (fun key h => agree key (h.imp_left SelectedDemand.viable))

end Lemma.Ir
