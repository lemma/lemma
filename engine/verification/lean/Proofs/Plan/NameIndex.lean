module
public import Proofs.Plan.OccDef
public import Proofs.Table.Slots
public import Proofs.Table.Counted

/-! Application names in one definition, in occurrence order. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The name that an application of the Lean has. -/
def scopeA_nameOf : Expr → Option Nat
  | .apply _ n _ => some n
  | _ => none

/-- The name that an application node has. -/
def scopeA_nameOfNode : ir.program.Node → Option Usize
  | .Apply _ n _ => some n
  | _ => none

theorem scopeA_name_rep {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) {n : ir.program.Node} (hn : nodes[i]? = some n) :
    (scopeA_nameOfNode n).map (·.val) = scopeA_nameOf e := by
  cases h <;> simp_all [scopeA_nameOfNode, scopeA_nameOf] <;> subst_vars <;> simp_all [NatRep]

theorem scopeA_names_eq (A : Annotations) (dl : Nat) (D : Definition) :
    D.names A dl = (D.occs A dl).filterMap (fun o => scopeA_nameOf o.1) := by
  unfold Definition.names
  congr 1

/-- The definition that an expression applies is given by its node. -/
theorem applied_definition_spec (rp : ir.program.Program) (u : Usize) {e : Expr}
    (h : ExprRep rp.exprs.nodes.val u.val e) :
    ∃ r, plan.occurrences.applied_definition rp u = ok r ∧
      match e with
      | .apply f _ _ => ∃ w, r = some w ∧ NatRep w f
      | _ => r = none := by
  cases h with
  | apply h' hd hn' ha =>
    exact ⟨some _, by simp [plan.occurrences.applied_definition, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_usize, h'], _, rfl, hd⟩
  | _ =>
    refine ⟨none, ?_, ?_⟩ <;>
    simp [plan.occurrences.applied_definition, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_usize, *]


open plan.occurrences TableSpec HeapSpec Lemma.Bytes

/-- The count and the emission loop select precisely the same operands.
Only the presence of the target matters for the reservation. -/
private theorem contributes {rp ra} {o : Occurrence} {e : Expr × Bool × Ann}
    (rep : OccurrenceRep rp ra o e) :
    ∃ r, applied_definition rp o.expr = ok r ∧
      (scopeA_nameOf e.1).toList.length = if r.isSome then 1 else 0 := by
  obtain ⟨r,call,post⟩ := applied_definition_spec rp o.expr rep.1
  refine ⟨r,call,?_⟩
  rcases e with ⟨x,b,a⟩
  cases x with
  | apply =>
    obtain ⟨w,rfl,_⟩ := post
    simp [scopeA_nameOf]
  | _ => simp [scopeA_nameOf,show r = none from post]

abbrev applicationNames (os : List (Expr × Bool × Ann)) :=
  os.filterMap fun o => scopeA_nameOf o.1

theorem applicationNames_step {os : List (Expr × Bool × Ann)} {i : Nat} (hi : i < os.length) :
    applicationNames (os.take (i + 1)) =
      applicationNames (os.take i) ++ (scopeA_nameOf os[i].1).toList := by
  unfold applicationNames
  rw [List.take_add_one,List.filterMap_append,List.getElem?_eq_getElem hi]
  simp only [Option.toList_some,List.filterMap_cons,List.filterMap_nil]
  cases scopeA_nameOf os[i].1 <;> rfl

theorem nameCount_room {rp ra P A} {dl : Nat} {D : Definition} (hin : WalkInputs rp ra P A)
    (hD : P.definitions[dl]? = some D) :
    64 * (D.names A dl).length ≤ Usize.max := by
  rw [scopeA_names_eq]
  have size := @List.length_filterMap_le _ _ (fun o : Expr × Bool × Ann => scopeA_nameOf o.1)
    (D.occs A dl)
  have bound : (D.occs A dl).length ≤ ((D.rootsOf A dl).map fun x => x.2.2.size).sum := by
    unfold Definition.occs Definition.roots
    rw [List.flatMap_map]
    exact rootsOcc_length_le _
  have spot := rootsOf_size_le_spot (A := A) hD
  have limit := hin.2.2.2.2.2.1
  omega

theorem names_count {rp ra} (occ : Slice Occurrence) (os : List (Expr × Bool × Ann))
    (rel : List.Forall₂ (OccurrenceRep rp ra) occ.val os) :
    plan.occurrences.count_applications rp occ ⦃ r => r.val = (applicationNames os).length ⦄ := by
  have length := rel.length_eq
  unfold plan.occurrences.count_applications count_applications_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize => occ.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ occ.val.length ∧
      q.1.val = (applicationNames (os.take q.2.val)).length)
  · rintro ⟨n,i⟩ ⟨valid,count⟩
    dsimp only at valid count ⊢
    unfold count_applications_loop.body
    by_cases h : i < Slice.len occ
    · have lt : i.val < occ.val.length := by scalar_tac
      have inside : i.val < os.length := by omega
      obtain ⟨r,call,inc⟩ := contributes (forall₂_getElem rel lt inside)
      have next := congrArg List.length (applicationNames_step inside)
      simp only [List.length_append,inc] at next
      have size : (applicationNames (os.take i.val)).length ≤ i.val :=
        le_trans (List.length_filterMap_le _ _) (by simp)
      have room := occ.property
      simp only [h,↓reduceIte]
      step as ⟨o,ho⟩
      rw [ho,call]
      simp only [bind_ok]
      cases r with
      | none =>
        simp at next
        simp
        step as ⟨j,hj⟩
        exact ⟨by omega,by rw [hj,next]; omega,by omega⟩
      | some u =>
        simp at next
        simp
        step as ⟨n',hn⟩
        step as ⟨j,hj⟩
        exact ⟨by omega,by rw [hj,next]; omega,by omega⟩
    · have done : i.val = os.length := by scalar_tac
      simp only [h,↓reduceIte,spec_ok]
      simpa [done] using count
  · simp [applicationNames]

abbrev NameState := eval.table.KeyTable × Usize

def NamePrefix (os : List (Expr × Bool × Ann)) (q : NameState) : Prop :=
  WfKeyTable q.1 ∧ q.2.val ≤ os.length ∧
  q.1.slots.val.length = 2 * (applicationNames os).length + 1 ∧
  keysOf q.1.entries.val = (applicationNames (os.take q.2.val)).map fun n => (n,0,0)

theorem applicationNames_split (os : List (Expr × Bool × Ann)) (i : Nat) :
    applicationNames os = applicationNames (os.take i) ++ applicationNames (os.drop i) := by
  unfold applicationNames
  rw [← List.filterMap_append,List.take_append_drop]

theorem NamePrefix.reserve {os : List (Expr × Bool × Ann)} {t : eval.table.KeyTable} {i : Usize}
    (prior : NamePrefix os (t,i)) (inside : i.val < os.length) {idKey : Usize}
    (seen : scopeA_nameOf os[i.val].1 = some idKey.val) :
    t.entries.val.length < (applicationNames os).length := by
  have split := applicationNames_split os (i.val+1)
  rw [applicationNames_step inside,seen] at split
  have sz := congrArg List.length split
  have old := congrArg List.length prior.2.2.2
  simp [keysOf] at old sz
  omega

theorem NamePrefix.repeated {os : List (Expr × Bool × Ann)} {t : eval.table.KeyTable} {i : Usize}
    (prior : NamePrefix os (t,i)) (inside : i.val < os.length) {idKey : Usize}
    (seen : scopeA_nameOf os[i.val].1 = some idKey.val)
    (found : ∃ e ∈ t.entries.val, e.key = (idKey,0#usize,0#usize)) :
    ¬ (applicationNames os).Nodup := by
  obtain ⟨e,mem,key⟩ := found
  have hit : (idKey.val,0,0) ∈ keysOf t.entries.val :=
    List.mem_map.mpr ⟨e,mem,by simp [key]⟩
  rw [prior.2.2.2] at hit
  have used : idKey.val ∈ applicationNames (os.take i.val) := by simpa using hit
  rw [applicationNames_split os (i.val + 1),applicationNames_step inside,seen]
  intro fresh
  exact (List.nodup_append.mp (List.nodup_append.mp fresh).1).2.2 _ used idKey.val (by simp) rfl

theorem names_distinct_trace {rp ra} (occ : Slice Occurrence) (os : List (Expr × Bool × Ann))
    (rel : List.Forall₂ (OccurrenceRep rp ra) occ.val os)
    (initial : eval.table.KeyTable) (wf : WfKeyTable initial)
    (empty : initial.entries = alloc.vec.Vec.new _)
    (slots : initial.slots.val.length = 2 * (applicationNames os).length + 1) :
    distinct_names rp occ initial ⦃ r =>
      Lemma.Machine.History
        (fun q : NameState => distinct_names_loop.body rp
          occ q.1 q.2) (fun q _ => NamePrefix os q) (initial,0#usize) r ∧
      (r = true ↔ (applicationNames os).Nodup) ⦄ := by
  have length := rel.length_eq
  unfold distinct_names distinct_names_loop
  apply Lemma.Machine.history
    (measure := fun q : NameState => occ.val.length - q.2.val)
    (inv := NamePrefix os) (post := fun b => b = true ↔ (applicationNames os).Nodup)
  · rintro ⟨t,i⟩ prior
    have ⟨valid,hi,capacity,keys⟩ := prior
    dsimp only at hi capacity keys valid ⊢
    unfold distinct_names_loop.body
    by_cases h : i < Slice.len occ
    · have lt : i.val < occ.val.length := by scalar_tac
      have inside : i.val < os.length := by omega
      simp only [h,↓reduceIte]
      step as ⟨o,ho⟩
      obtain ⟨hE,-⟩ := forall₂_getElem rel lt inside
      have rep : ExprRep rp.exprs.nodes.val o.expr.val os[i.val].1 := by rw [ho]; exact hE
      obtain ⟨node,get⟩ := Lemma.Link.ExprRep.node rep
      have nodeLt := (List.getElem?_eq_some_iff.mp get).1
      step as ⟨nd,hnd⟩
      have found : rp.exprs.nodes.val[o.expr.val]? = some nd := by
        rw [hnd]; exact List.getElem?_eq_getElem nodeLt
      have nm := scopeA_name_rep rep found
      have limit := occ.property
      have next := applicationNames_step inside
      rw [← nm] at next
      cases nd with
      | Apply a idKey args =>
        have seen : scopeA_nameOf os[i.val].1 = some idKey.val := nm.symm
        have room := prior.reserve inside seen
        have bound : (applicationNames os).length ≤ os.length := List.length_filterMap_le _ _
        obtain ⟨⟨added,t'⟩,call,insert,valid',growth⟩ := spec_imp_exists
          (insert_slots_spec t (idKey,0#usize,0#usize) i valid (by intro; omega))
        simp only [call,bind_ok,uncurry]
        rcases insert with ⟨rfl,_,grow⟩ | ⟨rfl,hit,rfl⟩
        · have add := growth rfl
          unfold SlotsAdd at add
          simp only [↓reduceIte]
          step as ⟨j,hj⟩
          refine ⟨prior,⟨valid',by dsimp only; omega,by dsimp only at *; omega,?_⟩,by omega⟩
          dsimp only
          rw [hj,next,grow]
          unfold keysOf at keys ⊢
          simp [keys,scopeA_nameOfNode]
        · simp [prior,prior.repeated inside seen hit]
      | _ =>
        simp only [scopeA_nameOfNode,Option.map_none,Option.toList_none,List.append_nil] at next
        step as ⟨j,hj⟩
        exact ⟨prior,⟨valid,by dsimp only; omega,capacity,by dsimp only; rw [hj,next,keys]⟩,by omega⟩
    · have last : i.val = os.length := by scalar_tac
      have nodup := (wfKeyTable_iff t).mp valid |>.1
      rw [keys,last,List.take_length] at nodup
      simp [h,prior,List.Nodup.of_map _ nodup]
  · exact ⟨wf,Nat.zero_le _,slots,by simp [empty,keysOf,applicationNames]⟩

theorem name_check_direct {rp ra P A} {dl : Nat} {D : Definition} (hin : WalkInputs rp ra P A)
    (hD : P.definitions[dl]? = some D) (occs : Slice Occurrence)
    (rep : List.Forall₂ (OccurrenceRep rp ra) occs.val (D.occs A dl)) :
    ∃ n b, check_names directRoots rp occs () = ok (.Ok (n,b),()) ∧
      n.val = (D.names A dl).length ∧ (b = true ↔ (D.names A dl).Nodup) := by
  obtain ⟨n,count,hn⟩ := spec_imp_exists (names_count occs _ rep)
  have length : n.val = (D.names A dl).length := by rw [scopeA_names_eq]; exact hn
  unfold check_names
  simp only [count,bind_ok]
  by_cases small : n < 2#usize
  · have lt : (D.names A dl).length < 2 := by scalar_tac
    have nd : (D.names A dl).Nodup := by
      revert lt
      generalize D.names A dl = names
      match names with
      | [] | [_] | _ :: _ :: _ => simp
    exact ⟨n,true,by simp [small],length,by simp [nd]⟩
  · have room := nameCount_room hin hD
    rw [← length] at room
    obtain ⟨t,run,empty,slots,repT⟩ := spec_imp_exists (PlanRoom.sized_spec n room)
    obtain ⟨b,call,_,distinct⟩ := spec_imp_exists
      (names_distinct_trace occs _ rep t repT.1 empty (by rw [slots,List.length_replicate,hn]))
    refine ⟨n,b,?_,length,?_⟩
    · simp [small,Direct.Insts.Lemma_irPlanOccurrencesRootBuffer.names,run,
        call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · rw [scopeA_names_eq]
      exact distinct

theorem Decide.namesDistinct_proof : Decide.namesDistinct := by
  intro rp ra P A occs dl D hin hD rep
  exact name_check_direct hin.walk hD occs rep

end Lemma.Link
