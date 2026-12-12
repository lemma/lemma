module
public import Proofs.Query.RoomLedgerOperand
public import Proofs.Query.RoomLedgerCanonPrefix
public import Proofs.Query.RustWorldElemProvLoop
public import Proofs.Query.RustWorldEnsure2
public import Proofs.Query.RustWorldGlobalComplete

/-! Class lookups made while an earlier lookup waits for its walk operand. -/

@[expose] public section

open Classical Aeneas Aeneas.Std

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren

variable {w : World} {T T' : List Key} {ρ σ π : Place}

theorem CanonPrefix.of_rootsFirst {ps ps' id s}
    (p : CanonPrefix w T ps id ρ T' ps' s π) (fixed : RootsFirst w T (Place.path ρ)) :
    T' = T ∧ π = ρ := by
  induction p with
  | start => exact ⟨rfl,rfl⟩
  | select prev first grown actual site below ih =>
    obtain ⟨rfl,rfl⟩ := ih
    have find := fixed _ first.1
    have mem : InT w _ _ := ⟨_,List.mem_of_find?_eq_some find,sameKey_refl _⟩
    simp [ins, mem, next_self (firstMet_find find)]

/-- Every missing walk operand is a leaf on a strict prefix of the root. This
includes an application with arguments and a supplied list with a fallback. -/
theorem walk_leaf_prefix {A L} (E : Env w A L) {root : Key} (site : Sited w root)
    (walk : WalkDem w (ToRoot root) σ) :
    LeafW w σ ∧ Place.path σ <+: root ∧ (Place.path σ).length < root.length := by
  obtain ⟨_,leaf,⟨n,pre⟩ | ⟨l,j,pre⟩⟩ := walk_props E (toRoot_keys site) walk
  all_goals
    refine ⟨leaf,(List.prefix_append ..).trans pre,?_⟩
    have h := pre.length_le
    simp at h
    omega

/-- The cursor of the suspended invocation has already passed every root of
the returned operand, including when the preceding selection renamed a row. -/
theorem walk_operand_fixed {A L s n} (E : Env w A L)
    (fixed : FixedIn w T s (Place.path π)) (first : FirstRoot (Place.path π) s n)
    (site : Sited w ((Place.path π).take n)) (walk : WalkDem w (ToRoot ((Place.path π).take n)) σ) :
    LeafW w σ ∧ RootsFirst w T (Place.path σ) ∧ (Place.path σ).length < (Place.path π).length := by
  obtain ⟨leaf,pre,short⟩ := walk_leaf_prefix E site walk
  have hn := first.1.le_length
  rw [List.length_take, Nat.min_eq_left hn] at short
  have sub := pre.trans (List.take_prefix n (Place.path π))
  refine ⟨leaf,?_,by omega⟩
  intro m root
  have hm := root.le_length
  have same := (ElemProvP.rootAt_pre sub hm).2 root
  rw [← ElemProvP.take_pre sub hm]
  apply fixed _ same
  by_contra! beyond
  have := first.2.2 m same beyond
  omega

theorem leaf_no_compute_need (leaf : LeafW w ρ) (need : DemE w ρ σ) : False := by
  rcases need with (read | unit) | elem
  · exact leaf_noRead leaf read
  · exact unitKey_not_leaf unit ‹LeafW w ρ›
  · rcases leaf with ⟨f,n,args,he⟩ | ⟨l,fb,D,m,d,he,_⟩ <;>
      simp [RecordJoin.elemList?, he] at elem

/-- The allocating lookup, including the cursor reached from its raw slot.
The lookup may have returned normally before a later cursor suspended. -/
def CursorOrigin (w : World) (T : List Key) (raw p : Place) : Prop :=
  ∃ initial input id t before s cur n after,
    CanonPrefix w initial input id raw t before s cur ∧ t <+: T ∧
    FirstRoot (Place.path cur) s n ∧ WalkDem w (ToRoot ((Place.path cur).take n)) p ∧
    p ∉ before ∧ p ∈ after ∧
    (ClassSelection w t ((Place.path cur).take n) before after ∨
      ∃ nodes wid W heap q need, ClassWait nodes w wid t ((Place.path cur).take n) before after W heap q need)

theorem CursorOrigin.extend {raw p} (h : CursorOrigin w T raw p) (pre : T <+: T') :
    CursorOrigin w T' raw p := by
  obtain ⟨a,b,i,t,ps,s,c,n,out,tr,ext,rest⟩ := h
  exact ⟨a,b,i,t,ps,s,c,n,out,tr,ext.trans pre,rest⟩

theorem CanonPrefix.cursorOrigins {A L initial input id raw out s cur wid G}
    (tr : CanonPrefix w initial input id raw T out s cur) (E : Env w A L)
    (model : CanonModel w wid G raw) (start : G initial) (met : ∀ t, G t → GoodMet w t) :
    G T ∧ ∀ p ∈ out, p ∈ input ∨ CursorOrigin w T raw p := by
  induction tr with
  | start => exact ⟨start,fun _ h => .inl h⟩
  | @select t ps k c n after prev first grown actual site below ih =>
    have fixed := loop_fixedIn (met _ ih.1) prev.loop (fixedIn_zero _ _)
    refine ⟨(model.1 _ _ _ _ ih.1 prev.loop first).2,?_⟩
    intro p mem
    by_cases old : p ∈ ps
    · exact (ih.2 p old).imp_right (fun origin => origin.extend (ins_prefix ..))
    · have walk := (actual.1 site (fun _ dem => (walk_operand_fixed E fixed first site dem).2.1) p mem).resolve_left old
      exact .inr ⟨_,_,_,_,_,_,_,_,_,prev,ins_prefix ..,first,walk,old,mem,.inl actual⟩

theorem ClassWait.cursorOrigins {A L initial input id raw before out s cur n nodes wid W heap q need G}
    (tr : CanonPrefix w initial input id raw T before s cur) (first : FirstRoot (Place.path cur) s n)
    (wait : ClassWait nodes w wid T ((Place.path cur).take n) before out W heap q need)
    (E : Env w A L) (model : CanonModel w wid G raw) (start : G initial)
    (met : ∀ t, G t → GoodMet w t) : ∀ p ∈ out, p ∈ input ∨ CursorOrigin w T raw p := by
  obtain ⟨run,earlier⟩ := tr.cursorOrigins E model start met
  have fixed := loop_fixedIn (met _ run) tr.loop (fixedIn_zero _ _)
  intro p mem
  by_cases old : p ∈ before
  · exact earlier p old
  · have walk := (wait.growth wait.site (fun _ dem => (walk_operand_fixed E fixed first wait.site dem).2.1) p mem).resolve_left old
    exact .inr ⟨_,_,_,_,_,_,_,_,_,tr,List.prefix_refl _,first,walk,old,mem,.inr ⟨_,_,_,_,_,_,wait⟩⟩

/-- A fresh slot made by a class walk on a fixed operand. Its producing root
and its fixed instance path remain available after the walk returns. -/
def FixedWalkSlot (w : World) (T : List Key) (p : Place) : Prop :=
  ∃ R, Sited w R ∧ WalkDem w (ToRoot R) p ∧ RootsFirst w T (Place.path p)

theorem ClassWalkGrowth.fixedSlots {A L s n old out} (E : Env w A L)
    (fixed : RootsFirst w T (Place.path π)) (first : FirstRoot (Place.path π) s n)
    (site : Sited w ((Place.path π).take n))
    (growth : ClassWalkGrowth w T ((Place.path π).take n) old out) :
    ∀ p ∈ out, p ∈ old ∨ FixedWalkSlot w T p := by
  have operands := fun p (walk : WalkDem w (ToRoot ((Place.path π).take n)) p) =>
    (walk_operand_fixed E (fun m hr _ => fixed m hr) first site walk).2.1
  intro p mem
  exact (growth site operands p mem).imp_right fun walk => ⟨_,site,walk,operands p walk⟩

theorem CanonPrefix.fixedSlots {A L old out id s} (E : Env w A L)
    (trace : CanonPrefix w T old id ρ T' out s π) (fixed : RootsFirst w T (Place.path ρ)) :
    ∀ p ∈ out, p ∈ old ∨ FixedWalkSlot w T p := by
  induction trace with
  | start => exact fun _ mem => .inl mem
  | select prev first grown actual site below ih =>
    obtain ⟨rfl,rfl⟩ := prev.of_rootsFirst fixed
    intro p mem
    exact (actual.1.fixedSlots E fixed first site p mem).elim (ih p) Or.inr

/-- The state used to follow a class reservation through the actual ensure stack. -/
structure ClassStack where
  stack : List Usize
  places : List Place
  table : List Key

/-- A walk operand keeps the outer root that paid for it. With none, only
the representative table is tracked (a standalone ensure). -/
def OnClassWalk (w : World) (origin : Option Key) (p : Place) : Prop :=
  ∀ R, origin = some R → WalkDem w (ToRoot R) p ∧ Place.path p <+: R

def ClassStack.leaf (w : World) (state : ClassStack) (i : Usize) (origin : Option Key := none) : Prop :=
  ∃ p, state.places[i.val]? = some p ∧ LeafW w p ∧ RootsFirst w state.table (Place.path p) ∧
    OnClassWalk w origin p

/-- All indices above the suspended parent belong to leaves whose roots have
already been selected. In the case of a fresh ensure the whole stack can be guarded. -/
def ClassStack.guarded (w : World) (state : ClassStack) (parent : Option Usize)
    (origin : Option Key := none) : Prop :=
  ∀ i, (match parent with
    | none => i ∈ state.stack
    | some p => [p,i].Sublist state.stack) → state.leaf w i origin

/-- The raw place whose record a nested ensure is trying to finish.
A target already decided as itself retains its raw source separately. -/
inductive OperandRoute (w : World) (root : Place) (T : List Key) : Place → Prop where
  | start : OperandRoute w root T root
  | walk {raw cur s n p} (parent : OperandRoute w root T raw)
      (loop : Loop w T 0 raw s cur) (first : FirstRoot (Place.path cur) s n)
      (site : Sited w ((Place.path cur).take n)) (operand : WalkDem w (ToRoot ((Place.path cur).take n)) p) :
      OperandRoute w root T p
  | compute {raw c p} (parent : OperandRoute w root T raw)
      (decided : Done w T raw c) (demand : DemE w c p) (operand : OperandNeed w c p) : OperandRoute w root T p

theorem OperandRoute.extend {root p} (route : OperandRoute w root T p) (pre : T <+: T') :
    OperandRoute w root T' p := by
  induction route with
  | start => exact .start
  | walk parent loop first site operand ih => exact .walk ih (loop_prefix pre loop) first site operand
  | compute parent decided demand operand ih => exact .compute ih (done_prefix pre decided) demand operand

def OperandFrame (w : World) (root : Place) (T : List Key) (p : Place) (self : Prop) : Prop :=
  OperandRoute w root T p ∨ ∃ raw, OperandRoute w root T raw ∧ Done w T raw p ∧ self

theorem OperandFrame.extend {root p a b} (origin : OperandFrame w root T p a)
    (pre : T <+: T') (kept : a → b) : OperandFrame w root T' p b := by
  rcases origin with req | ⟨raw,req,done,flag⟩
  · exact .inl (req.extend pre)
  · exact .inr ⟨_,req.extend pre,done_prefix pre done,kept flag⟩

/-- Each pushed ID is located in the output vector. A move of an occupied
ID still records why this parent asked for it. -/
def PushOrigins (w : World) (T : List Key) (p : Place) (ps : List Place) (more : List Usize) : Prop :=
  ∀ i ∈ more, ∃ q, ps[i.val]? = some q ∧
    ((Done w T p q ∧ q ≠ p) ∨ (Done w T p p ∧ OperandNeed w p q))

/-- A pop, a class-walk push, or a decided operand's retry. For a class-walk
push the trace and the returned error come from the same invocation. -/
inductive ClassTurn (w : World) : Usize → ClassStack → ClassStack → Option Key → Prop where
  | pop {st i ps ps' T T' p} (distinct : ps'.Nodup) (slot : ps[i.val]? = some p) (grown : ps <+: ps')
      (stable : RootsFirst w T (Place.path p) → T' = T)
      (growth : LeafW w p → RootsFirst w T (Place.path p) →
        ∀ x ∈ ps', x ∈ ps ∨ FixedWalkSlot w T x) :
      ClassTurn w i ⟨st ++ [i],ps,T⟩ ⟨st,ps',T'⟩ none
  | walk {st i dep ps ps' T T' p need cur s n before nodes wid W heap q}
      (trace : CanonPrefix w T ps i p T' before s cur) (grown : before <+: ps')
      (first : FirstRoot (Place.path cur) s n)
      (wait : ClassWait nodes w wid T' ((Place.path cur).take n) before ps' W heap q need)
      (slot : ps'[dep.val]? = some need)
      (guard : ClassStack.guarded w ⟨pushTop (st ++ [i]) dep,ps',T'⟩ (some i) (some ((Place.path cur).take n))) :
      ClassTurn w i ⟨st ++ [i],ps,T⟩ ⟨pushTop (st ++ [i]) dep,ps',T'⟩ (some ((Place.path cur).take n))
  | needs {st i ps ps' T T' p} (more : List Usize) (slot : ps[i.val]? = some p)
      (grown : ps <+: ps') (sources : PushOrigins w T' p ps' more) (other : LeafW w p → RootsFirst w T (Place.path p) → False) :
      ClassTurn w i ⟨st ++ [i],ps,T⟩ ⟨more.foldl pushTop (st ++ [i]),ps',T'⟩ none

private theorem classSlot_extend {ps ps' : List Place} (pre : ps <+: ps') {st st' T i origin}
    (h : ClassStack.leaf w ⟨st,ps,T⟩ i origin) : ClassStack.leaf w ⟨st',ps',T⟩ i origin := by
  obtain ⟨p,hp,leaf,fixed⟩ := h
  exact ⟨p,getElem?_of_prefix pre hp,leaf,fixed⟩

private theorem guarded_push {st : List Usize} {ps ps' T i parent origin}
    (guard : ClassStack.guarded w ⟨st,ps,T⟩ parent origin) (pre : ps <+: ps')
    (child : ClassStack.leaf w ⟨pushTop st i,ps',T⟩ i origin) :
    ClassStack.guarded w ⟨pushTop st i,ps',T⟩ parent origin := by
  intro j hj
  by_cases eq : j = i
  · exact eq ▸ child
  apply classSlot_extend pre (guard j ?_)
  cases parent with
  | none =>
    rcases List.mem_append.mp hj with he | last
    · exact List.mem_of_mem_erase he
    · exact (eq (List.mem_singleton.mp last)).elim
  | some p =>
    change [p,j].Sublist (st.erase i ++ [i]) at hj
    have old : [p,j].Sublist (st.erase i) := by
      obtain ⟨xs,ys,split,hxs,hys⟩ := List.sublist_append_iff.mp hj
      rcases ys with _ | ⟨x,ys⟩
      · simp at split; exact split ▸ hxs
      · have tail := hys.length_le
        have nil : ys = [] := by simpa using tail
        subst nil
        have last := congrArg List.getLast? split
        simp at last
        subst x
        exact (eq (List.mem_singleton.mp (hys.subset List.mem_cons_self))).elim
    exact old.trans (List.erase_sublist ..)

/-- Once a returned operand has become active, every further step above the
suspended parent keeps the class table. A nested suspension pushes exactly
one smaller leaf. A decided leaf cannot return a compute or rename retry. -/
theorem ClassTurn.guarded {A L} (E : Env w A L) {i before after parent origin event}
    (turn : ClassTurn w i before after event) (all : before.guarded w parent origin)
    (active : before.leaf w i origin) :
    after.table = before.table ∧ after.guarded w parent origin ∧ before.places <+: after.places := by
  obtain ⟨p,hp,leaf,fixed,source⟩ := active
  cases turn with
  | pop distinct slot grown stable growth =>
    cases Option.some.inj (hp.symm.trans slot)
    cases stable fixed
    refine ⟨rfl,?_,grown⟩
    intro j hj
    apply classSlot_extend grown (all j ?_)
    cases parent with
    | none => exact List.mem_append_left _ hj
    | some => exact hj.trans (List.sublist_append_left ..)
  | walk trace grown first wait slot =>
    obtain ⟨old,atId⟩ := trace.slots
    have inputSlot : _ := getElem?_of_prefix old hp
    cases Option.some.inj (inputSlot.symm.trans atId)
    obtain ⟨rfl,rfl⟩ := trace.of_rootsFirst fixed
    obtain ⟨child,roots,_⟩ := walk_operand_fixed E (fun n hn _ => fixed n hn) first wait.site wait.demand
    refine ⟨rfl,guarded_push all (old.trans grown) ⟨_,slot,child,roots,?_⟩,old.trans grown⟩
    intro R atRoot
    apply And.intro (walk_mono (h := wait.demand) (fun _ pre =>
      pre.trans ((List.take_prefix _ _).trans (source R atRoot).2)))
    exact (walk_leaf_prefix E wait.site wait.demand).2.1.trans
      ((List.take_prefix _ _).trans (source R atRoot).2)
  | needs more slot grown sources other =>
    cases Option.some.inj (hp.symm.trans slot)
    exact (other leaf fixed).elim

/-- A class wait establishes the guard for the parent whose lookup returned
the error. Earlier stack entries can be arbitrary. -/
theorem classWait_guard {A L} (E : Env w A L) {st : List Usize} {i dep ps ps' T T' p need cur s n before nodes wid W heap q}
    (unique : i ∉ st) (good : GoodMet w T')
    (trace : CanonPrefix w T ps i p T' before s cur) (grown : before <+: ps')
    (first : FirstRoot (Place.path cur) s n)
    (wait : ClassWait nodes w wid T' ((Place.path cur).take n) before ps' W heap q need)
    (slot : ps'[dep.val]? = some need) :
    ClassStack.guarded w ⟨pushTop (st ++ [i]) dep,ps',T'⟩ (some i) (some ((Place.path cur).take n)) := by
  obtain ⟨leaf,fixed,_⟩ := walk_operand_fixed E (loop_fixedIn good trace.loop (fixedIn_zero _ _)) first wait.site wait.demand
  apply guarded_push (ps := before) (pre := grown) (child := ⟨_,slot,leaf,fixed,fun _ eq => Option.some.inj eq ▸
    ⟨wait.demand,(walk_leaf_prefix E wait.site wait.demand).2.1⟩⟩)
  intro j hj
  change [i,j].Sublist (st ++ [i]) at hj
  have two := List.sublist_append_iff.mp hj
  obtain ⟨xs,ys,split,hxs,hys⟩ := two
  cases xs with
  | nil => simp at split; subst ys; have := hys.length_le; simp at this
  | cons x xs =>
    simp at split
    exact (unique (split.1 ▸ hxs.subset List.mem_cons_self)).elim

/-- A chain of concrete ensure turns before a particular parent advances again.
The parent stays on the stack, so every top is above it. With no parent the
same induction covers an entire ensure invocation on a fixed leaf. -/
def ClassInterval (w : World) (parent : Option Usize) (a b : ClassStack) : Prop :=
  Relation.ReflTransGen (fun x y => ∃ i event, (match parent with
    | none => i ∈ x.stack
    | some p => [p,i].Sublist x.stack) ∧ ClassTurn w i x y event) a b

theorem ClassInterval.stable {A L} (E : Env w A L) {parent a b origin}
    (steps : ClassInterval w parent a b) (guard : a.guarded w parent origin) :
    b.table = a.table ∧ b.guarded w parent origin ∧ a.places <+: b.places := by
  induction steps with
  | refl => exact ⟨rfl,guard,List.prefix_refl _⟩
  | tail prev step ih =>
    obtain ⟨i,event,active,turn⟩ := step
    obtain ⟨same,more,pre⟩ := turn.guarded E ih.2.1 (ih.2.1 i (by cases parent <;> exact active))
    exact ⟨same.trans ih.1,more,ih.2.2.trans pre⟩

/-- Old slots and the pending first-root allowance survive every nested turn
before retry. The conclusion uses the original budget and original indices. -/
theorem ClassInterval.reservation {A L} (E : Env w A L) {parent a b G ids root origin}
    (steps : ClassInterval w parent a b) (guard : a.guarded w parent origin)
    (paid : PrefixSlots G ids (ins w a.table root) a.places) :
    PrefixSlots G ids (ins w b.table root) a.places ∧
      ∀ (i : Nat) p, a.places[i]? = some p → b.places[i]? = some p := by
  obtain ⟨same,_,pre⟩ := steps.stable E guard
  exact ⟨same.symm ▸ paid,fun _ _ => getElem?_of_prefix pre⟩

/-- A retry replays the already selected part of the original walk at the
suspension table. Until it selects the suspended root, the remaining old
cursor steps describe exactly what it still has to replay. -/
theorem CanonPrefix.retryCursor {T : List Key} {input out id raw Tf s cur k atRoot n}
    (prior : Loop w T 0 raw k atRoot) (first : FirstRoot (Place.path atRoot) k n)
    (retry : CanonPrefix w T input id raw Tf out s cur) :
    ins w T ((Place.path atRoot).take n) <+: Tf ∨
      (Tf = T ∧ Loop w T s cur k atRoot) := by
  induction retry with
  | start => exact .inr ⟨rfl,prior⟩
  | select prev chosen grown actual site below ih =>
    rcases ih with released | ⟨rfl,remaining⟩
    · exact .inl (released.trans (ins_prefix ..))
    cases remaining with
    | refl =>
      cases FirstRoot.unique first chosen
      exact .inl (List.prefix_refl _)
    | step nextRoot sited inside belowOld tail =>
      cases FirstRoot.unique nextRoot chosen
      apply Or.inr
      have same : ins w _ _ = _ := ite_eq_left inside
      rw [same]
      exact ⟨rfl,tail⟩

/-- At every retry cursor the original slots are still paid. Before the
suspended selection the budget is available at that same root; after it
the actual table extends the budget. A finished retry has released it. -/
theorem retry_saved_cursor {A L} (E : Env w A L) {a b : ClassStack} {id : Usize} {raw : Place}
    {origin : Option Key} (guard : a.guarded w (some id) origin)
    (steps : ClassInterval w (some id) a b) {k atRoot n}
    (prior : Loop w a.table 0 raw k atRoot) (first : FirstRoot (Place.path atRoot) k n)
    {G ids} (paid : PrefixSlots G ids (ins w a.table ((Place.path atRoot).take n)) a.places)
    {out Tf s cur} (retry : CanonPrefix w b.table b.places id raw Tf out s cur) :
    (PrefixSlots G ids Tf a.places ∨
      (Tf = a.table ∧ PrefixSlots G ids (ins w Tf ((Place.path atRoot).take n)) a.places ∧
        Loop w Tf s cur k atRoot)) ∧
    ((∀ j, RootAt (Place.path cur) j → j ≤ s) → PrefixSlots G ids Tf a.places) := by
  have stable := (steps.stable E guard).1
  rw [stable] at retry
  rcases retry.retryCursor prior first with released | ⟨rfl,remaining⟩
  · exact ⟨.inl (paid.extend released),fun _ => paid.extend released⟩
  refine ⟨.inr ⟨rfl,paid,remaining⟩,?_⟩
  intro stop
  cases remaining with
  | refl => exact (Nat.not_lt_of_ge (stop _ first.1) first.2.1).elim
  | step pending _ _ _ _ => exact (Nat.not_lt_of_ge (stop _ pending.1) pending.2.1).elim

/-- The selected first root on the parent's retry uses the very table of the
suspension. Its allowance covers the old slots both before and after that selection. -/
theorem retry_first_selection {A L} (E : Env w A L) {a b : ClassStack} {id : Usize} {raw : Place}
    {origin : Option Key} {rootLen : Nat} (first : FirstRoot (Place.path raw) 0 rootLen)
    (slot : a.places[id.val]? = some raw)
    (guard : a.guarded w (some id) origin) (steps : ClassInterval w (some id) a b)
    {G ids} (paid : PrefixSlots G ids (ins w a.table ((Place.path raw).take rootLen)) a.places)
    {ps' T' s c} (retry : CanonPrefix w b.table b.places id raw T' ps' s c)
    (stop : ∀ n, RootAt (Place.path c) n → n ≤ s) :
    b.places[id.val]? = some raw ∧
    firstMet w T' ((Place.path raw).take rootLen) =
      firstMet w (ins w a.table ((Place.path raw).take rootLen)) ((Place.path raw).take rootLen) ∧
    PrefixSlots G ids T' a.places := by
  obtain ⟨stable,_,pre⟩ := steps.stable E guard
  obtain ⟨allowance,indices⟩ := steps.reservation E guard paid
  refine ⟨indices _ _ slot,?_,allowance.extend (retry.release (.root first) ?_)⟩
  · rw [← stable]
    exact retry.firstMet stop first (List.prefix_refl _)
  · rintro ⟨rfl,rfl⟩
    exact fun _ => (Nat.not_lt_of_ge (stop _ first.1)) first.2.1

end Lemma.Link.QueryWorld
