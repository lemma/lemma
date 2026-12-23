module
public import Proofs.StabilityTotal
public import Proofs.StepAgree
public import Proofs.QueryRankWorldPathInv
public import Proofs.QueryTwoMergeBase
public import Proofs.QueryRankWorldAnswer
public import Proofs.QueryFiniteReadsBase
public import Proofs.QueryOptionalRows

@[expose] public section
namespace Lemma.Ir
namespace StablePlaced
open QueryDepthW.Rank QueryDepthW.QueryTwo

variable {c t : Ctx} {A : Annotations} {M N : Memo} {π ρ : Place}
  {rs ss : List Place} {o u : Outcome}

/-- A supplied amount can only name rows of lists. No extension changes those lists,
even if the amount is inside a range or another list. -/
theorem row_agree (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    {d l : Nat} {T : Ty} {rv : ReqVal} (shape : Shape c d l T rv)
    {k : Key} (key : rv.RowKey k) : t.req k = c.req k := by
  induction key generalizing T with
  | @amount n fs f p rest i j mem path =>
    cases shape with
    | amount _ _ names _ =>
      obtain ⟨_,_,site,_⟩ := names f mem
      obtain ⟨a,b,D,m,owner,hd,hm,hg,ht⟩ := RKP.site_row path site
      by_cases supplied : t.req (p ++ [.label i]) = none
      · cases old : c.req (p ++ [.label i]) with
        | none => exact supplied
        | some v => exact ext.2.2.2.1 _ _ old
      have legal := valid.intake.legal _ supplied
      rw [Ctx.eq_withReq ext.1 ext.2.1 ext.2.2.1] at legal
      obtain ⟨q,z,_,_,_,eq,_,_,_,_,_,unbound⟩ := legal
      obtain ⟨hp,hl⟩ := List.append_inj' eq rfl
      have hi : i = z := by simpa using hl
      subst q z
      have lists : ListsNeverMissing c.prog c.ann := by rw [setup.ann]; exact setup.planned.hlists
      apply lists.unchanged ext
      rcases ht with h | h
      · exact ⟨p,i,a,D,m,_,rfl,owner,hd,hm,hg,h,by rw [h]; exact Or.inr (.inl ⟨b,rfl⟩),unbound⟩
      · exact ⟨p,i,a,D,m,_,rfl,owner,hd,hm,hg,h,by rw [h]; exact Or.inr (.inr ⟨b,rfl⟩),unbound⟩
  | rangeLo _ ih => cases shape with | range a _ => exact ih a
  | rangeHi _ ih => cases shape with | range _ b => exact ih b
  | item mem _ ih => cases shape with | list _ xs => exact ih (xs _ mem)

/-- A path through a fixed set of rows has the same reads. Only instance values
are needed from the memo along the path. -/
theorem path (rel : M.Rel N) {q : Key} (x : PathRead c M q o rs)
    (y : PathRead c N q u ss) : o = u ∧ rs = ss := by
  cases x with
  | inst h made =>
    cases y with
    | inst h' _ =>
      obtain ⟨rfl,rfl⟩ := h.eq (r' := c.req) rel h'
      exact ⟨rfl,rfl⟩
    | missing _ _ _ _ _ _ no eq _ =>
      obtain ⟨_,r,_⟩ := made _ _ _ _ eq
      rw [no] at r
      cases r
  | missing h made hd hm _ _ no eq _ =>
    cases y with
    | inst _ made' =>
      obtain ⟨_,r,_⟩ := made' _ _ _ _ eq
      rw [no] at r
      cases r
    | missing h' made' hd' hm' _ _ no' eq' _ =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := missing_unique made made' no no' (eq.symm.trans eq')
      obtain ⟨rfl,rfl⟩ := h.eq (r' := c.req) rel h'
      cases hd.symm.trans hd'
      cases hm.symm.trans hm'
      exact ⟨rfl,rfl⟩

theorem paths (rel : M.Rel N) {w : Outcome} {ks : List Key} {os us : List Outcome}
    (xs : PathsReadW c M w ks os rs) (ys : PathsReadW c N w ks us ss) :
    os = us ∧ rs = ss := by
  induction xs generalizing us ss with
  | nil => cases ys; exact ⟨rfl,rfl⟩
  | read ok h _ ih =>
    cases ys with
    | wrong no _ => exact (no ok).elim
    | read _ h' tail =>
      obtain ⟨rfl,rfl⟩ := path rel h h'
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩
  | wrong no _ ih =>
    cases ys with
    | read ok _ _ => exact (no ok).elim
    | wrong _ tail =>
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

mutual

theorem supplied (rel : M.Rel N) {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rs ss : List Place} {o u : Outcome}
    (x : ReadsSup c M Φ i l Tm T rv rs o) (y : ReadsSup c N Φ i l Tm T rv ss u) :
    rs ⊆ ss := by
  cases x with
  | wrong | bool | num | text | ratio | rowsInst | rowsRow => simp
  | amount shape h _ _ =>
    cases y with
    | wrong no => exact (no shape).elim
    | amount _ h' _ _ =>
      obtain ⟨rfl,rfl⟩ := paths rel h h'
      exact List.Subset.refl _
  | range shape a b _ =>
    cases y with
    | wrong no => exact (no shape).elim
    | range _ a' b' _ =>
      intro x hx
      exact List.mem_append.mpr ((List.mem_append.mp hx).imp (fun h => supplied rel a a' h) (fun h => supplied rel b b' h))
  | list shape items _ =>
    cases y with
    | wrong no => exact (no shape).elim
    | list _ items' _ => exact suppliedItems rel items items'

theorem suppliedItems (rel : M.Rel N) {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {e : Elem} {xs : List ReqVal} {rs ss : List Place} {os us : List Outcome}
    (x : ReadsItems c M Φ i l Tm e xs rs os) (y : ReadsItems c N Φ i l Tm e xs ss us) :
    rs ⊆ ss := by
  cases x with
  | nil => simp
  | cons a b =>
    cases y with
    | cons a' b' =>
      intro x hx
      exact List.mem_append.mpr ((List.mem_append.mp hx).imp (fun h => supplied rel a a' h) (fun h => suppliedItems rel b b' h))

end

theorem force {a : Thunk} (x : Forces M a rs o) (y : Forces N a ss u) : rs = ss := by
  cases x <;> cases y <;> rfl

theorem keys (rel : M.Rel N) {ts : List Thunk} {os us : List Outcome}
    (x : Keys c M ts rs os) (y : Keys c N ts ss us) : rs ⊆ ss := by
  induction x generalizing ss us with
  | nil => simp
  | cons hf hp _ _ ih =>
    cases y with
    | cons hf' hp' _ tail =>
      cases (hf.ob rel hf').val_left
      cases hp.symm.trans hp'
      cases force hf hf'
      exact fun _ hx => List.mem_append.mpr ((List.mem_append.mp hx).imp_right (fun h => ih tail h))
    | none hf' no _ => exact (no _ (hf.ob rel hf').val_left).elim
  | none hf _ _ ih =>
    cases y with
    | cons hf' _ _ tail =>
      cases force hf hf'
      exact fun _ hx => List.mem_append.mpr ((List.mem_append.mp hx).imp
        (List.mem_append_left _) (fun h => ih tail h))
    | none hf' _ tail =>
      cases force hf hf'
      exact fun _ hx => List.mem_append.mpr ((List.mem_append.mp hx).imp_right (fun h => ih tail h))

theorem finds (rel : M.Rel N) {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} (x : Finds c M op Φ cond k ts rs o)
    (y : Finds c N op Φ cond k ts ss u) : rs ⊆ ss := by
  induction x generalizing ss u with
  | nil => simp
  | isTrue h hf =>
    cases y with
    | isTrue _ hf' => cases force hf hf'; exact List.Subset.refl _
    | isFalse h' _ => cases rel.val h h'
    | other h' no => exact (rel.noValue h h' no).elim
  | isFalse h _ ih =>
    cases y with
    | isTrue h' _ => cases rel.val h h'
    | isFalse _ tail =>
      exact fun _ hx => List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun h => ih tail h))
    | other h' no => exact (rel.noValue h h' no).elim
  | other => cases y <;> simp

theorem elements {Φ : Frame} {op l b : Expr} {v : Value} {ts : List Thunk}
    (body : op.bodyOp? = some (l,b)) (list : N ⟨Φ,l⟩ = some (.val v))
    (elems : v.asList? = some ts) (mem : ρ ∈ ⟨Φ,l⟩ :: elementPlaces op Φ ts b) :
    MayRead t N ⟨Φ,op⟩ ρ := by
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .part (by simp [Expr.framedParts, body])
  obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp mem
  exact .element body list elems (List.getElem?_eq_getElem hi)

/-- Short circuiting can drop a junction read, but all operands and all list body
frames are still places. Other dynamic reads follow the same instance and thunk. -/
theorem read (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (rel : M.Rel N) (x : Step c M π rs o) (y : Step t N π ss u) (mem : ρ ∈ rs) :
    MayRead t N π ρ := by
  have prog := ext.1
  have asReq := Ctx.eq_withReq prog ext.2.1 ext.2.2.1
  have newRead := @MayRead.read t N π ρ ss u y
  cases x with
  | boolean | number | text | self | apply | list | givenPresent => cases mem
  | prim | violate | range | lower | upper | member | append | lookup | isVeto | top =>
    apply newRead
    cases y
    exact mem
  | map | mapNone | filterNone | sortNone | anyNone | allNone | findNone | sumNone
      | productNone | firstEmpty | firstNone | lastEmpty | lastNone | uniqueNone | indexNone
      | projectNone | givenFallback =>
    obtain rfl := List.mem_singleton.mp mem
    exact .part (by simp [Expr.framedParts, Expr.bodyOp?, Expr.parts])
  | and h _ | or h _ =>
    obtain ⟨_,hp,rfl⟩ := mem_places (QueryDepthW.TS.seekGetJunction_sub h _ mem)
    exact .part hp
  | choose h =>
    obtain ⟨_,hp,rfl⟩ := finB_chooses_sub h _ mem
    apply MayRead.part
    simp only [Expr.framedParts, Expr.bodyOp?, Expr.parts, List.mem_cons, List.mem_flatMap,
      List.mem_reverse, List.not_mem_nil, or_false] at hp ⊢
    exact hp
  | «name» hd hm _ =>
    apply newRead
    cases y with
    | «name» hd' hm' _ =>
      rw [prog,hd] at hd'
      cases hd'
      cases hm.symm.trans hm'
      exact mem
  | binder ht hf =>
    apply newRead
    cases y with
    | binder ht' hf' =>
      cases ht.symm.trans ht'
      cases force hf hf'
      exact mem
  | project he hd hm _ =>
    apply newRead
    cases y with
    | project he' hd' hm' _ =>
      cases rel.val he he'
      rw [prog,hd] at hd'
      cases hd'
      cases hm.symm.trans hm'
      exact mem
    | projectNone he' no => exact (rel.noValue he he' no).elim
  | sizeOf _ hd he _ _ =>
    apply newRead
    cases y with
    | sizeOf _ hd' he' _ _ =>
      rw [prog,hd] at hd'
      cases hd'
      cases he.symm.trans he'
      exact mem
  | givenBound hb hf =>
    apply newRead
    cases y with
    | givenBound hb' hf' =>
      cases hb.symm.trans hb'
      cases force hf hf'
      exact mem
    | givenSupplied hb' | givenFallback hb' | givenPresent hb' => cases hb.symm.trans hb'
  | givenSupplied hb hd hm hr hs =>
    apply newRead
    cases y with
    | givenBound hb' => cases hb.symm.trans hb'
    | givenFallback _ hr' | givenPresent _ hr' => cases (ext.2.2.2.1 _ _ hr).symm.trans hr'
    | givenSupplied _ hd' hm' hr' hs' =>
      rw [prog,hd] at hd'
      cases hd'
      cases hm.symm.trans hm'
      cases (ext.2.2.2.1 _ _ hr).symm.trans hr'
      rw [asReq] at hs'
      exact supplied rel hs (hs'.ofAgree fun sh _ key => row_agree setup valid ext sh key) mem
  | unit hg _ _ =>
    apply newRead
    cases y with
    | unit hg' _ _ =>
      apply List.mem_append.mpr
      refine (List.mem_append.mp mem).imp_right ?_
      apply sizePlaces_sub _ _ _
      exact (hg.ob rel hg').imp fun a _ h => by
        cases a with
        | val => exact .inl h.val_left.symm
        | violation => exact .inr (by intro v; simp)
  | filter hl hv _ _ | sort hl hv _ _ | sum hl hv _ _ | product hl hv _ _ =>
    cases y
    · rename_i hl' _ _
      exact elements rfl (by rw [hl', rel.val hl hl']) hv mem
    · rename_i no hl'
      exact (rel.noValue hl hl' no).elim
  | any hl hv h _ | all hl hv h _ =>
    cases y
    · rename_i hl' _ _
      apply elements rfl (by rw [hl', rel.val hl hl']) hv
      exact List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right
        (QueryDepthW.TS.seekGetJunction_sub h _))
    · rename_i no hl'
      exact (rel.noValue hl hl' no).elim
  | find hl hv h =>
    apply newRead
    cases y with
    | find hl' hv' h' =>
      cases rel.val hl hl'
      cases hv.symm.trans hv'
      rw [asReq] at h'
      exact List.cons_subset_cons _ (finds rel h h'.ofWith) mem
    | findNone hl' no => exact (rel.noValue hl hl' no).elim
  | first hl hv hf =>
    apply newRead
    cases y with
    | first hl' hv' hf' =>
      cases rel.val hl hl'
      cases hv.symm.trans hv'
      cases force hf hf'
      exact mem
    | firstEmpty hl' hv' => cases rel.val hl hl'; cases hv.symm.trans hv'
    | firstNone hl' no => exact (rel.noValue hl hl' no).elim
  | last hl hv ht hf =>
    apply newRead
    cases y with
    | last hl' hv' ht' hf' =>
      cases rel.val hl hl'
      cases hv.symm.trans hv'
      cases ht.symm.trans ht'
      cases force hf hf'
      exact mem
    | lastEmpty hl' hv' => cases rel.val hl hl'; cases hv.symm.trans hv'; simp at ht
    | lastNone hl' no => exact (rel.noValue hl hl' no).elim
  | index hl hv h _ | unique hl hv h _ =>
    apply newRead
    cases y
    · rename_i hv' h' hl' _
      cases rel.val hl hl'
      cases hv.symm.trans hv'
      rw [asReq] at h'
      exact List.cons_subset_cons _ (keys rel h h'.ofWith) mem
    · rename_i no hl'
      exact (rel.noValue hl hl' no).elim

variable {es ts : List Entry}

theorem keep (total : TotalLaw t ts) (rel : (Memo.ofEntries es).Rel (Memo.ofEntries ts))
    (p : Placed t (Memo.ofEntries ts) π) {v : Value} (h : Memo.ofEntries es π = some (.val v)) :
    Memo.ofEntries ts π = some (.val v) := by
  obtain ⟨e,he,rfl⟩ := total.2.1 _ p
  have found := Memo.ofEntries_of_mem total.1.1 he
  exact found.trans (congrArg some (rel.val h found))

theorem may (setup : Setup c A) (valid : Setup t A) (total : TotalLaw t ts)
    (ext : Extends c t) (rel : (Memo.ofEntries es).Rel (Memo.ofEntries ts))
    (p : Placed t (Memo.ofEntries ts) π) (m : MayRead c (Memo.ofEntries es) π ρ) :
    MayRead t (Memo.ofEntries ts) π ρ := by
  cases m with
  | part h => exact .part h
  | @element Φ e l b v xs a j hb hl hv ht =>
    have l := Placed.read p (.part (p := l) (by simp [Expr.framedParts,hb]))
    exact .element hb (keep total rel l hl) hv ht
  | read x mem =>
    obtain ⟨e,he,rfl⟩ := total.2.1 _ p
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
    exact read setup valid ext rel x (step_full total.1 hi) mem

mutual

theorem placed (setup : Setup c A) (valid : Setup t A) (total : TotalLaw t ts)
    (ext : Extends c t) (rel : (Memo.ofEntries es).Rel (Memo.ofEntries ts))
    {π : Place} (p : Placed c (Memo.ofEntries es) π) : Placed t (Memo.ofEntries ts) π :=
  match π, p with
  | _, .root h => by
    apply Placed.root
    simpa only [Ctx.RootPlace,Ctx.rootInstance,ext.1] using h
  | _, .read h m => by
    have next := placed setup valid total ext rel h
    exact .read next (may setup valid total ext rel next m)
  | _, .list h hv ht he => by
    have next := placed setup valid total ext rel h
    exact .list next (keep total rel next hv) ht he
  | _, .inst h hj hd hm => by
    exact .inst (value setup valid total ext rel h) hj (by rw [ext.1]; exact hd) hm
  | _, .size h hj hd ht hr => by
    exact .size (value setup valid total ext rel h) hj (by rw [ext.1]; exact hd) ht hr

theorem value (setup : Setup c A) (valid : Setup t A) (total : TotalLaw t ts)
    (ext : Extends c t) (rel : (Memo.ofEntries es).Rel (Memo.ofEntries ts))
    {v : Value} (h : PlacedValue c (Memo.ofEntries es) v) :
    PlacedValue t (Memo.ofEntries ts) v :=
  match v, h with
  | _, .place p hv => by
    have next := placed setup valid total ext rel p
    exact .place next (keep total rel next hv)
  | _, .ready h ht hr => .ready (value setup valid total ext rel h) ht hr
  | _, .row h hr => .row (value setup valid total ext rel h) hr

end
end StablePlaced

/-- Extending an accepted request preserves every place of its total answer,
including those that a short-circuiting evaluation no longer visits. -/
theorem HasEntry.extends {c t : Ctx} {A : Annotations} {π : Place} {es ts : List Entry}
    (setup : Setup c A) (valid : Setup t A) (law : TotalLaw c es)
    (total : TotalLaw t ts) (ext : Extends c t) (entry : HasEntry es π) :
    HasEntry ts π := by
  have rel : (Memo.ofEntries es).Rel (Memo.ofEntries ts) := by
    intro p o u h h'
    obtain ⟨_,e,he,hp,rfl⟩ := QueryDepthW.Rank.RKA.entry_of_memo h
    obtain ⟨_,a,ha,ha',rfl⟩ := QueryDepthW.Rank.RKA.entry_of_memo h'
    exact stabilityOb_of_sited' c t A es ts (framesSited' setup law.1 law.placedIn)
      setup valid law.1 law.placedIn total.1 ext e (List.mem_of_getElem? he) a
      (List.mem_of_getElem? ha) (hp.trans ha'.symm)
  obtain ⟨e,he,rfl⟩ := entry
  exact total.2.1 _ (StablePlaced.placed setup valid total ext rel (law.2.2 _ he))

end Lemma.Ir
