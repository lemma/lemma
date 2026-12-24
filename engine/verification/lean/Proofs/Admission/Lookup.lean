module
public import Proofs.Admission.Record

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir

namespace Lemma.Link.Admission
open HeapSpec plan.admission.evidence

variable {T : Type} {t next : Targets} {xs : List T} {key : T → TargetKey}
    {k : TargetKey} {hit : TargetKey → Prop} {index : Option Usize}

theorem Tracks.lookup (track : Tracks t (xs.map key) hit)
    (call : t.mark k = ok (index,next)) (select : T → Bool)
    (test : ∀ x, select x = true ↔ key x = k) :
    (∀ x ∈ xs, key x = k → ∃ j, index = some j ∧ xs[j.val]? = some x) ∧
    (match index with
     | none => xs.find? select = none
     | some j => ∃ x, xs[j.val]? = some x ∧ xs.find? select = some x) := by
  have trivial : Tracks t (xs.map key) (fun _ => True) :=
    ⟨track.aligned,track.order,by intros; trivial⟩
  obtain ⟨_,atKey,found⟩ := trivial.mark True.intro call
  have first : ∀ x ∈ xs, key x = k → ∃ j, index = some j ∧ xs[j.val]? = some x := by
    intro x mem eq
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    have pos := atKey i (by rw [List.getElem?_map,get,Option.map_some,eq])
    obtain ⟨j,someJ,atJ⟩ := Option.map_eq_some_iff.mp pos
    exact ⟨j,someJ,by rwa [atJ]⟩
  refine ⟨first,?_⟩
  cases lookup : xs.find? select with
  | none =>
    cases index with
    | none => rfl
    | some j =>
      have pos := found j rfl
      rw [List.getElem?_map,Option.map_eq_some_iff] at pos
      obtain ⟨x,get,eq⟩ := pos
      exact (List.find?_eq_none.mp lookup _ (List.mem_of_getElem? get) ((test x).mpr eq)).elim
  | some x =>
    obtain ⟨j,eq,pos⟩ := first x (List.mem_of_find?_eq_some lookup)
      ((test x).mp (List.find?_some lookup))
    subst index
    exact ⟨x,pos,rfl⟩

private theorem sameWord {x y : Usize} : x.val = y.val ↔ x = y :=
  ⟨usize_ext,fun e => by rw [e]⟩

theorem member_key_eq (d l : Usize) (m : ir.annotations.MemberAnn) :
    (m.definition.val == d.val && m.label.val == l.val) = true ↔
      memberKey m = (d,l,0#usize) := by
  simp [memberKey, sameWord]

theorem unit_key_eq (d m u : Usize) (r : ir.annotations.SizeAnn) :
    (r.definition.val == d.val && r.measure.val == m.val && r.unit.val == u.val) = true ↔
      unitKey r = (d,m,u) := by
  simp [unitKey, sameWord,and_assoc]

def readTarget (a : ir.annotations.Annotations) (rows : alloc.vec.Vec T)
    (root : T → Usize) (id : Option Usize) (u : Uses)
    (counts expressions : Slice U64) (expr : Usize) :
    Result (Uses × ir.annotations.Annotations × Bool) :=
  match id with
  | none => do
    let (b,v) ← u.record counts expressions expr none
    ok (v,a,b)
  | some j => do
    let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) rows j
    let (b,v) ← u.record counts expressions expr (some (root m))
    ok (v,a,b)

theorem read_target {a b : ir.annotations.Annotations} {rows : alloc.vec.Vec T}
    {counts expressions : Slice U64} {expr : Usize} {u v : Uses} {okRow : Bool}
    (root : T → Usize) (track : Tracks t (rows.val.map key) hit)
    (call : t.mark k = ok (index,next)) (select : T → Bool)
    (test : ∀ x, select x = true ↔ key x = k)
    (read : readTarget a rows root index u counts expressions expr = ok (v,b,okRow)) :
    b = a ∧ (okRow = true →
      Recorded u v counts expressions expr ((rows.val.find? select).map root) ∧
      ∀ x ∈ rows.val, key x = k → (root x).val < counts.val.length) := by
  obtain ⟨entry,found⟩ := track.lookup call select test
  cases index with
  | none =>
    unfold readTarget at read
    obtain ⟨⟨res,out⟩,record,done⟩ := (bind_eq_ok ..).mp read
    cases ok_injective done
    refine ⟨rfl,?_⟩
    rintro rfl
    have same : rows.val.find? select = none := found
    rw [same]
    refine ⟨recorded record,?_⟩
    intro x h hx
    obtain ⟨_,bad,_⟩ := entry x h hx
    cases bad
  | some j =>
    obtain ⟨x,get,same⟩ := found
    simp only [readTarget,vec_index_ok get,bind_ok] at read
    obtain ⟨⟨res,out⟩,record,done⟩ := (bind_eq_ok ..).mp read
    cases ok_injective done
    refine ⟨rfl,?_⟩
    rintro rfl
    rw [same,Option.map_some]
    refine ⟨recorded record,?_⟩
    intro y h hy
    obtain ⟨i,eq,pos⟩ := entry y h hy
    cases Option.some.inj eq
    cases Option.some.inj (get.symm.trans pos)
    exact (recorded record).root_lt

end Lemma.Link.Admission
