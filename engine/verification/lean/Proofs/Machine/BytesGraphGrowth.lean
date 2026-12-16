module
public import Proofs.Machine.BytesGraphCounts
public import Proofs.Steps.Replay

/-! Insert histories of the four physical indexes. A successful builder
operation only appends, including operations on shared suffixes. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.eval.query.graph Lemma.eval.table

namespace Lemma.Machine

theorem Inserts.trans {t u v : KeyTable} (h : Inserts t u) (k : Inserts u v) : Inserts t v := by
  induction k with
  | refl => exact h
  | step _ eq ih => exact ih.step eq

theorem insertLength {t u : KeyTable} {k v a} (h : t.insert k v = ok (a,u)) :
    t.entries.val.length ≤ u.entries.val.length ∧ u.entries.val.length ≤ t.entries.val.length + 1 := by
  unfold KeyTable.insert at h
  obtain ⟨o,-,h⟩ := (bind_eq_ok ..).mp h
  dsimp only at h
  split at h
  · obtain ⟨i,-,h⟩ := (bind_eq_ok ..).mp h
    obtain ⟨j,-,h⟩ := (bind_eq_ok ..).mp h
    obtain ⟨b,hb,h⟩ := (bind_eq_ok ..).mp h
    have same : b.entries = t.entries := by
      split at hb
      · unfold KeyTable.grow at hb
        obtain ⟨i,-,h⟩ := (bind_eq_ok ..).mp hb
        obtain ⟨j,-,h⟩ := (bind_eq_ok ..).mp h
        obtain ⟨s,-,h⟩ := (bind_eq_ok ..).mp h
        obtain ⟨s',-,h⟩ := (bind_eq_ok ..).mp h
        cases Result.ok_injective h
        rfl
      · cases Result.ok_injective hb
        rfl
    obtain ⟨w,hw,h⟩ := (bind_eq_ok ..).mp h
    obtain ⟨i,-,h⟩ := (bind_eq_ok ..).mp h
    obtain ⟨j,-,h⟩ := (bind_eq_ok ..).mp h
    obtain ⟨⟨x,back⟩,-,h⟩ := (bind_eq_ok ..).mp h
    cases Result.ok_injective h
    simp [Replay.vec_push_ok_val hw,same]
  · cases Result.ok_injective h
    simp

theorem Inserts.length {t u : KeyTable} (path : Inserts t u) :
    t.entries.val.length ≤ u.entries.val.length := by
  induction path with
  | refl => exact le_rfl
  | step _ eq ih => exact ih.trans (insertLength eq).1

theorem Inserts.slotsOfRoom {t u : KeyTable} (path : Inserts t u) (new : KeyTable.new = ok t)
    (room : u.entries.val.length + 1 ≤ Usize.max) :
    WfKeyTable u ∧ u.slots.val.length ≤ max 16 (4 * u.entries.val.length) := by
  induction path with
  | refl =>
    obtain ⟨b,hb,-,wf,sz⟩ := spec_imp_exists Lemma.Bytes.table_new_slots_spec
    rw [new,Result.ok.injEq] at hb
    subst b
    exact ⟨wf,by omega⟩
  | @step x y key value added path eq ih =>
    have bound := Nat.add_le_add_right (insertLength eq).1 1 |>.trans room
    obtain ⟨wf,sz⟩ := ih bound
    obtain ⟨p,hp,ins,wf',slots⟩ := spec_imp_exists
      (Lemma.Bytes.insert_slots_spec x key value wf (by omega))
    rw [eq,Result.ok.injEq] at hp
    subst p
    exact ⟨wf', Lemma.Bytes.Inserted.slots_le ins slots sz⟩

theorem Inserts.slotsOfCount {t u : KeyTable} (path : Inserts t u) (new : KeyTable.new = ok t)
    (room : u.entries.val.length ≤ 2^57) (word : Usize.max = 2 ^ 64 - 1) :
    WfKeyTable u ∧ u.slots.val.length ≤ max 16 (4 * u.entries.val.length) := by
  exact path.slotsOfRoom new (by omega)

theorem Inserts.slots {t u : KeyTable} (path : Inserts t u) (new : KeyTable.new = ok t)
    (room : u.entries.val.length ≤ graphLimit) (word : Usize.max = 2 ^ 64 - 1) :
    WfKeyTable u ∧ u.slots.val.length ≤ max 16 (4 * u.entries.val.length) :=
  path.slotsOfCount new (room.trans (by decide)) word

structure Growth (b u : GraphBuilder) : Prop where
  keys : Inserts b.keys u.keys
  patterns : b.pats.val.length ≤ u.pats.val.length
  patIndex : Inserts b.pat_index u.pat_index
  edges : b.edges.val.length ≤ u.edges.val.length
  edgeIndex : Inserts b.edge_index u.edge_index
  ends : b.ends.items.val.length ≤ u.ends.items.val.length
  endIndex : Inserts b.ends.index u.ends.index

namespace Growth

variable {b c d : GraphBuilder}

theorem refl : Growth b b := ⟨.refl,le_rfl,.refl,le_rfl,.refl,le_rfl,.refl⟩

theorem trans (x : Growth b c) (y : Growth c d) : Growth b d :=
  ⟨x.keys.trans y.keys,x.patterns.trans y.patterns,x.patIndex.trans y.patIndex,
    x.edges.trans y.edges,x.edgeIndex.trans y.edgeIndex,x.ends.trans y.ends,x.endIndex.trans y.endIndex⟩

theorem pat {p i} (h : b.pat p = ok (i,c)) : Growth b c := by
  unfold GraphBuilder.pat at h
  obtain ⟨key,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨o,-,h⟩ := (bind_eq_ok ..).mp h
  dsimp only at h
  split at h
  · obtain ⟨v,push,h⟩ := (bind_eq_ok ..).mp h
    obtain ⟨i,-,h⟩ := (bind_eq_ok ..).mp h
    obtain ⟨⟨a,t⟩,ins,h⟩ := (bind_eq_ok ..).mp h
    obtain ⟨j,-,h⟩ := (bind_eq_ok ..).mp h
    cases Result.ok_injective h
    exact ⟨.refl,by simp [Replay.vec_push_ok_val push],.step .refl ins,le_rfl,.refl,le_rfl,.refl⟩
  · cases Result.ok_injective h
    exact .refl

theorem fresh {i} (h : b.fresh = ok (i,c)) : Growth b c := by
  unfold GraphBuilder.fresh at h
  obtain ⟨x,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨y,-,h⟩ := (bind_eq_ok ..).mp h
  cases Result.ok_injective h
  exact ⟨.refl,le_rfl,.refl,le_rfl,.refl,le_rfl,.refl⟩

theorem node {key i} (h : b.node key = ok (i,c)) : Growth b c := by
  unfold GraphBuilder.node at h
  obtain ⟨o,-,h⟩ := (bind_eq_ok ..).mp h
  split at h
  · obtain ⟨⟨n,d⟩,f,h⟩ := (bind_eq_ok ..).mp h
    obtain ⟨⟨a,t⟩,ins,h⟩ := (bind_eq_ok ..).mp h
    cases Result.ok_injective h
    exact (fresh f).trans ⟨.step .refl ins,le_rfl,.refl,le_rfl,.refl,le_rfl,.refl⟩
  · cases Result.ok_injective h
    exact .refl

theorem bindKey {key n i} (h : b.bind key n = ok (i,c)) : Growth b c := by
  unfold GraphBuilder.bind at h
  obtain ⟨x,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨⟨a,t⟩,ins,h⟩ := (bind_eq_ok ..).mp h
  cases Result.ok_injective h
  exact ⟨.step .refl ins,le_rfl,.refl,le_rfl,.refl,le_rfl,.refl⟩

theorem edge {x p y i} (h : b.edge x p y = ok (i,c)) : Growth b c := by
  unfold GraphBuilder.edge at h
  obtain ⟨u,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨v,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨⟨n,d⟩,q,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨⟨a,t⟩,ins,h⟩ := (bind_eq_ok ..).mp h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨w,push,h⟩ := (bind_eq_ok ..).mp h
    cases Result.ok_injective h
    exact (pat q).trans ⟨.refl,le_rfl,.refl,by simp [Replay.vec_push_ok_val push],
      .step .refl ins,le_rfl,.refl⟩
  · cases Result.ok_injective h
    exact (pat q).trans ⟨.refl,le_rfl,.refl,le_rfl,.step .refl ins,le_rfl,.refl⟩

theorem endNode {i} (h : b.end_node = ok (i,c)) : Growth b c := by
  unfold GraphBuilder.end_node at h
  obtain ⟨⟨n,d⟩,q,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨⟨a,s⟩,e,h⟩ := (bind_eq_ok ..).mp h
  cases Result.ok_injective h
  unfold GraphBuilder.end at e
  obtain ⟨u,-,e⟩ := (bind_eq_ok ..).mp e
  obtain ⟨⟨ad,is⟩,eq,e⟩ := (bind_eq_ok ..).mp e
  cases Result.ok_injective e
  unfold eval.query.table.IdSet.insert at eq
  obtain ⟨⟨flag,t⟩,ins,eq⟩ := (bind_eq_ok ..).mp eq
  simp only [uncurry_apply_pair] at eq
  split at eq
  · obtain ⟨w,push,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    exact (node q).trans ⟨.refl,le_rfl,.refl,le_rfl,.refl,by simp [Replay.vec_push_ok_val push],
      .step .refl ins⟩
  · cases Result.ok_injective eq
    exact (node q).trans ⟨.refl,le_rfl,.refl,le_rfl,.refl,le_rfl,.step .refl ins⟩

theorem chain {x segs y} (h : b.chain_to x segs y = ok c) : Growth b c := by
  unfold GraphBuilder.chain_to at h
  obtain ⟨u,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨v,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨i,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨⟨d,a⟩,loopEq,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨s,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨p,-,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨⟨ad,r⟩,e,h⟩ := (bind_eq_ok ..).mp h
  cases Result.ok_injective h
  refine trans ?_ (edge e)
  unfold GraphBuilder.chain_to_loop at loopEq
  refine QueryCanon.loop_ok_inv (fun z => Growth b z.1) (fun z => Growth b z.1) ?_ .refl loopEq
  rintro ⟨d,atId,j⟩ prev r eq
  simp only [GraphBuilder.chain_to_loop.body] at eq
  split at eq
  · obtain ⟨s,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨p,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨⟨k,d1⟩,part,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨⟨n,d2⟩,key,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨⟨ad,d3⟩,edgeEq,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j',-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    exact prev.trans ((pat part).trans ((node key).trans (edge edgeEq)))
  · cases Result.ok_injective eq
    exact prev

end Growth
end Lemma.Machine
