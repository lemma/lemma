module
public import Proofs.Machine.BytesStoreRun
public import Proofs.Machine.BytesGraphFinish
public import Proofs.Query.GlobalAttempts

/-! Retained indexes of copied children, size and list ids, and canonical reads. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.HeapSpec
open Lemma.Link.QueryWorld Lemma.eval.query.world Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

theorem single {s s' : IdSet} {id b} (call : s.insert id = ok (b,s')) :
    Inserts s.index s'.index := by
  unfold IdSet.insert at call
  obtain ⟨⟨added,t⟩,ins,rest⟩ := (bind_eq_ok ..).mp call
  cases added with
  | true =>
    obtain ⟨v,-,rest⟩ := (bind_eq_ok ..).mp rest
    cases Result.ok_injective rest
    exact .step .refl ins
  | false =>
    cases Result.ok_injective rest
    exact .step .refl ins

theorem join {s s' : IdSet} {other b} (call : s.insert_all other = ok (b,s')) :
    Inserts s.index s'.index := by
  unfold IdSet.insert_all IdSet.insert_all_loop at call
  refine QueryCanon.loop_ok_inv (fun z => Inserts s.index z.1.index)
    (fun z => Inserts s.index z.2.index) ?_ .refl call
  rintro ⟨cur,a,i⟩ prev r eq
  simp only [IdSet.insert_all_loop.body] at eq
  split at eq
  · obtain ⟨id,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨⟨changed,next⟩,ins,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨added,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    exact prev.trans (single ins)
  · cases Result.ok_injective eq
    exact prev

def Built (s : IdSet) : Prop :=
  ∃ t, KeyTable.new = ok t ∧ Inserts t s.index

theorem builtNew {s : IdSet} (new : IdSet.new = ok s) : Built s := by
  unfold IdSet.new at new
  obtain ⟨t,kt,new⟩ := (bind_eq_ok ..).mp new
  cases Result.ok_injective new
  exact ⟨t,kt,.refl⟩

theorem Built.more {s t : IdSet} (start : Built s) (path : Inserts s.index t.index) :
    Built t := by
  obtain ⟨first,new,prior⟩ := start
  exact ⟨first,new,prior.trans path⟩

theorem copyBuilt {a s : IdSet} (items : a.copy = ok s) : Built s := by
  unfold IdSet.copy at items
  obtain ⟨first,new,items⟩ := (bind_eq_ok ..).mp items
  obtain ⟨⟨b,last⟩,all,items⟩ := (bind_eq_ok ..).mp items
  cases Result.ok_injective items
  exact (builtNew new).more (join all)

theorem canonicalBuilt {s : IdSet} (prod : CanonicalSet s) : Built s := by
  obtain ⟨V,src,call⟩ := prod
  unfold eval.query.world.World.canonical_ids at call
  obtain ⟨first,new,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨last,path,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  unfold eval.query.world.World.canonical_ids_loop at path
  refine QueryCanon.loop_ok_inv (fun z => Built z.1) Built ?_ (builtNew new) path
  rintro ⟨cur,i⟩ prev r eq
  simp only [eval.query.world.World.canonical_ids_loop.body] at eq
  split at eq
  · obtain ⟨x,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨y,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨⟨b,next⟩,ins,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    exact Built.more prev (single ins)
  · cases Result.ok_injective eq
    exact prev

def Copies (v : alloc.vec.Vec Reached) : Prop :=
  ∀ x ∈ v.val, ∃ src : IdSet, src.copy = ok x.reads

theorem pushed {v u : alloc.vec.Vec Reached} {add} (init : Copies v)
    (call : push_reached v add = ok u) : Copies u := by
  unfold push_reached push_reached_loop at call
  refine QueryCanon.loop_ok_inv (fun z => Copies z.1) Copies ?_ init call
  rintro ⟨cur,i⟩ prev r eq
  simp only [push_reached_loop.body] at eq
  split at eq
  · obtain ⟨x,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨s,copy,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨next,push,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    intro y mem
    change y ∈ next.val at mem
    rw [Replay.vec_push_ok_val push] at mem
    rcases List.mem_append.mp mem with old | last
    · exact prev y old
    cases List.mem_singleton.mp last
    exact ⟨x.reads,copy⟩
  · cases Result.ok_injective eq
    exact prev

variable {W : eval.query.world.World} {h : eval.heap.Heap} {i d l : Usize} {s : IdSet}

theorem appsCopies {a leads r} (call : W.global_apps h d a leads (alloc.vec.Vec.new _) = ok r) :
    Copies r.2.2.2 := by
  unfold eval.query.world.World.global_apps eval.query.world.World.global_apps_loop at call
  refine QueryCanon.loop_ok_inv (fun z => Copies z.2.2.1) (fun z => Copies z.2.2.2) ?_
    (by simp [Copies]) call
  rintro ⟨V,hv,ch,k⟩ prev t eq
  simp only [eval.query.world.World.global_apps_loop.body] at eq
  split at eq
  · obtain ⟨⟨⟨u,v,w⟩,value⟩,-,eq⟩ := (bind_eq_ok ..).mp eq
    simp only [uncurry_apply_pair] at eq
    split at eq
    · obtain ⟨b,-,eq⟩ := (bind_eq_ok ..).mp eq
      split at eq
      · obtain ⟨⟨res,X,hx⟩,-,eq⟩ := (bind_eq_ok ..).mp eq
        obtain ⟨cf,-,eq⟩ := (bind_eq_ok ..).mp eq
        split at eq
        · obtain ⟨next,push,eq⟩ := (bind_eq_ok ..).mp eq
          obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
          cases Result.ok_injective eq
          exact pushed prev push
        · obtain ⟨stop,-,eq⟩ := (bind_eq_ok ..).mp eq
          cases Result.ok_injective eq
          exact prev
      · obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
        cases Result.ok_injective eq
        exact prev
    · obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
      cases Result.ok_injective eq
      exact prev
  · cases Result.ok_injective eq
    exact prev

theorem insertGrowth {p r} (call : W.insert_id p s = ok r) : Inserts s.index r.2.index := by
  unfold eval.query.world.World.insert_id at call
  obtain ⟨⟨x,X⟩,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨b,next⟩,ins,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  exact single ins

inductive SizeFrames (h : eval.heap.Heap) (i sd : Usize) (units : TourUnits) :
    Usize → eval.heap.Heap → Prop where
  | start : SizeFrames h i sd units 0#usize h
  | skip {k j x a m u} : SizeFrames h i sd units k x →
      units.index_usize k = ok (a,m,u) → a ≠ sd → k + 1#usize = ok j → SizeFrames h i sd units j x
  | write {k j x y f m u} : SizeFrames h i sd units k x →
      units.index_usize k = ok (sd,m,u) → DraftCall x (.FrameRoot i none) f y →
      k + 1#usize = ok j → SizeFrames h i sd units j y

def OwnFrames (h : eval.heap.Heap) (i : Usize) (site : Option Usize) (units : TourUnits)
    (hv : eval.heap.Heap) :=
  match site with
  | none => hv = h
  | some sd => ∃ j, ¬ j < units.len ∧ SizeFrames h i sd units j hv

theorem sizeGrowth {site units r} (call : W.own_sizes h i site units s = ok r)
    (cap : r.2.1.cells.val.length ≤ 2^55) :
    Inserts s.index r.2.2.index ∧ OwnFrames h i site units r.2.1 := by
  unfold eval.query.world.World.own_sizes at call
  cases site with
  | none =>
    cases Result.ok_injective call
    exact ⟨.refl,rfl⟩
  | some sd =>
    unfold eval.query.world.World.site_sizes at call
    obtain ⟨last,path,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    unfold eval.query.world.World.site_sizes_loop at path
    revert cap
    refine QueryCanon.loop_ok_inv
      (fun z => z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.cells.val.length ≤ 2^55 →
        Inserts s.index z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.index ∧ SizeFrames h i sd units z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun z => z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.cells.val.length ≤ 2^55 →
        Inserts s.index z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.index ∧ OwnFrames h i (some sd) units z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      ?_ (fun _ => ⟨.refl,.start⟩) path
    intro cur prev t eq
    simp only [eval.query.world.World.site_sizes_loop.body] at eq
    split at eq
    · obtain ⟨⟨a,b,c⟩,slot,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨next,step,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨j,inc,eq⟩ := (bind_eq_ok ..).mp eq
      cases Result.ok_injective eq
      split at step
      · rename_i same
        subst a
        obtain ⟨⟨X,hx,mine⟩,ins,step⟩ := (bind_eq_ok ..).mp step
        cases Result.ok_injective step
        unfold eval.query.world.World.insert_size at ins
        obtain ⟨⟨frame,h1⟩,make,ins⟩ := (bind_eq_ok ..).mp ins
        obtain ⟨expr,-,ins⟩ := (bind_eq_ok ..).mp ins
        obtain ⟨⟨Y,out⟩,push,ins⟩ := (bind_eq_ok ..).mp ins
        cases Result.ok_injective ins
        intro cap
        have paid := rootWrite make cap
        obtain ⟨growth,frames⟩ := prev ((Replay.intern_ok_len paid.1).trans cap)
        exact ⟨growth.trans (insertGrowth push),.write frames slot paid inc⟩
      · rename_i diff
        cases Result.ok_injective step
        intro cap
        exact ⟨(prev cap).1,.skip (prev cap).2 slot diff inc⟩
    · rename_i stop
      cases Result.ok_injective eq
      intro cap
      exact ⟨(prev cap).1,_,stop,(prev cap).2⟩

theorem firstGrowth {lead r} (call : W.first_rows h i l lead s = ok r) :
    Inserts s.index r.2.2.2.index := by
  unfold eval.query.world.World.first_rows at call
  split at call
  · obtain ⟨⟨o,h1⟩,-,call⟩ := (bind_eq_ok ..).mp call
    simp only [uncurry_apply_pair] at call
    split at call
    · cases Result.ok_injective call
      exact .refl
    unfold eval.query.world.World.lead_rows at call
    obtain ⟨⟨X,mine⟩,ins,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨empty,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨res,Y,hy⟩,-,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact insertGrowth ins
  · cases Result.ok_injective call
    exact .refl

theorem rowGrowth {atSite leads r} (call : W.global_rows h i l atSite leads s = ok r) :
    Inserts s.index r.2.2.2.index := by
  unfold eval.query.world.World.global_rows at call
  obtain ⟨d,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨label,b,f⟩,-,call⟩ := (bind_eq_ok ..).mp call
  simp only [uncurry_apply_pair] at call
  split at call
  · split at call <;> exact firstGrowth call
  · cases Result.ok_injective call
    exact .refl

theorem prefixGrowth {site leads count X hx prior rows k}
    (path : RowPrefix W h i site leads s count X hx prior rows k) :
    Inserts s.index prior.index ∧ Copies rows := by
  induction path with
  | start => exact ⟨.refl,by simp [Copies]⟩
  | next _ _ row push _ ih => exact ⟨ih.1.trans (rowGrowth row),pushed ih.2 push⟩

theorem memberGrowth {atSite leads r} (call : W.global_member_rows h i d atSite leads s = ok r) :
    Inserts s.index r.2.2.2.index ∧ ∀ v, r.1 = .Ok v → Copies v := by
  unfold eval.query.world.World.global_member_rows at call
  obtain ⟨count,-,call⟩ := (bind_eq_ok ..).mp call
  unfold eval.query.world.World.global_member_rows_loop at call
  refine QueryCanon.loop_ok_inv (fun z => Inserts s.index z.2.2.1.index ∧ Copies z.2.2.2.1)
    (fun z => Inserts s.index z.2.2.2.index ∧ ∀ v, z.1 = .Ok v → Copies v)
    ?_ ⟨.refl,by simp [Copies]⟩ call
  rintro ⟨V,hv,mine,ch,k⟩ ⟨prev,copies⟩ t eq
  simp only [eval.query.world.World.global_member_rows_loop.body] at eq
  split at eq
  · obtain ⟨⟨res,X,hx,next⟩,row,eq⟩ := (bind_eq_ok ..).mp eq
    have path := prev.trans (rowGrowth row)
    cases res with
    | Ok val =>
      simp only [uncurry_apply_pair,branch_ok',bind_ok] at eq
      obtain ⟨out,push,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
      cases Result.ok_injective eq
      exact ⟨path,pushed copies push⟩
    | Err q =>
      simp only [uncurry_apply_pair,branch_err',from_residual_err',bind_ok] at eq
      cases Result.ok_injective eq
      exact ⟨path,fun _ e => by cases e⟩
  · cases Result.ok_injective eq
    exact ⟨prev,fun _ e => by cases e; exact copies⟩

end Lemma.Machine.GlobalBytes
