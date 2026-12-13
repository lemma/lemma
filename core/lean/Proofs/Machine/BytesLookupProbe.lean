module
public import Proofs.Machine.BytesProbe

/-! First probe the point chain. On a miss, visit range positions until
the first hit, skipping other arities and absent scalar kinds. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.keyed

namespace Lemma.Machine.GlobalBytes

variable (h : eval.heap.Heap) (idx : KeyedIndex) (rows : Slice eval.heap.Row)
  (vs keys : Slice Usize) (ks : Slice primitives.Sc)

abbrev chainBody (key : Usize × Usize × Usize) (z : Option Usize × Option Usize) :=
  match_in_chain_loop.body h idx.groups idx.next rows vs key keys ks z.1 z.2

def ChainProbe (key : Usize × Usize × Usize) (found : Option Usize) :=
  match_in_chain h idx rows vs key keys ks = ok found ∧
  ∃ head, idx.firsts.get key = ok head ∧
    History (chainBody h idx rows vs keys ks key) (fun z out => match out with
      | .done y => y = z.2
      | .cont (next,hit) => ∃ g members, z = (some g,none) ∧
        idx.groups.val[g.val]? = some members ∧ idx.next.val[g.val]? = some next ∧
        GroupProbe h rows vs members.deref keys ks key.2.1 hit)
      (head,none) found

abbrev probeBody (z : Option Usize × Usize) :=
  find_row_loop.body h idx rows vs keys ks z.1 z.2

def RowProbe (found : Option Usize) :=
  find_row h idx rows vs keys ks = ok found ∧
  ∃ hash first, hash_points h keys (Array.to_slice (Std.Array.empty Usize)) = ok hash ∧
    ChainProbe h idx rows vs keys ks (hash,0#usize,0#usize) first ∧
    History (probeBody h idx rows vs keys ks) (fun z out => match out with
      | .done y => y = z.1
      | .cont (hit,j) => z.1 = none ∧ j.val = z.2.val+1 ∧ ∃ len p,
        idx.places.val[z.2.val]? = some (len,p) ∧
        if len = keys.len then ∃ id kind, keys.val[p.val]? = some id ∧ eval.orders.sc_kind h id = ok kind ∧
          match kind with
          | none => hit = none
          | some k => ∃ x off, hash_points h keys (Array.to_slice (Array.make 1#usize [p])) = ok x ∧
            p + 1#usize = ok off ∧ ChainProbe h idx rows vs keys ks (x,off,k) hit
        else hit = none)
      (first,0#usize) found

variable {h idx rows vs keys ks}

theorem chainProbe {nodes key found} (wf : WfHeap nodes h) (reads : MatchReads h)
    (valid : ∀ x ∈ ks.val, ScalarValid x)
    (call : match_in_chain h idx rows vs key keys ks = ok found) :
    ChainProbe h idx rows vs keys ks key found := by
  refine ⟨call,?_⟩
  unfold match_in_chain at call
  obtain ⟨head,get,run⟩ := (bind_eq_ok ..).mp call
  refine ⟨head,get,okHistory run ?_⟩
  rintro ⟨cur,hit⟩ out body
  cases hit <;> cases cur <;> try (cases Result.ok_injective body; rfl)
  rename_i g
  dsimp only [chainBody,match_in_chain_loop.body] at body
  obtain ⟨i,expect,body⟩ := (bind_eq_ok ..).mp body
  cases Result.ok_injective (show ok g = ok i from expect)
  obtain ⟨y,probe,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨next,link,body⟩ := (bind_eq_ok ..).mp body
  cases Result.ok_injective body
  split at probe
  · rename_i point
    obtain ⟨members,slot,test⟩ := (bind_eq_ok ..).mp probe
    refine ⟨g,members,rfl,QueryCanon.vec_index_eq_ok slot,QueryCanon.vec_index_eq_ok link,?_⟩
    rw [point]
    exact pointProbe reads valid test
  · rename_i range
    obtain ⟨members,slot,probe⟩ := (bind_eq_ok ..).mp probe
    obtain ⟨p,sub,test⟩ := (bind_eq_ok ..).mp probe
    exact ⟨g,members,rfl,QueryCanon.vec_index_eq_ok slot,QueryCanon.vec_index_eq_ok link,
      rangeProbe wf reads valid range sub test⟩

theorem rowProbe {nodes found} (wf : WfHeap nodes h) (reads : MatchReads h)
    (valid : ∀ x ∈ ks.val, ScalarValid x) (call : find_row h idx rows vs keys ks = ok found) :
    RowProbe h idx rows vs keys ks found := by
  refine ⟨call,?_⟩
  unfold find_row at call
  obtain ⟨s,empty,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective empty
  obtain ⟨hash,mix,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨first,point,run⟩ := (bind_eq_ok ..).mp call
  refine ⟨hash,first,mix,chainProbe wf reads valid point,okHistory run ?_⟩
  rintro ⟨found,i⟩ out body
  cases found with
  | some j => cases Result.ok_injective body; rfl
  | none =>
    dsimp only [probeBody,find_row_loop.body] at body
    simp only [core.option.Option.is_none,Option.isNone,↓reduceIte] at body
    split at body
    · obtain ⟨⟨len,p⟩,slot,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨hit,test,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      refine ⟨rfl,by simpa using (usize_add_eq_ok.mp inc).2,len,p,QueryCanon.vec_index_eq_ok slot,?_⟩
      split at test
      · rename_i same
        rw [ite_eq_left same]
        obtain ⟨id,get,test⟩ := (bind_eq_ok ..).mp test
        obtain ⟨kind,sc,test⟩ := (bind_eq_ok ..).mp test
        refine ⟨id,kind,QueryCanon.slice_index_eq_ok get,sc,?_⟩
        cases kind with
        | none => exact (Result.ok_injective test).symm
        | some k =>
          obtain ⟨single,one,test⟩ := (bind_eq_ok ..).mp test
          cases Result.ok_injective one
          obtain ⟨x,make,test⟩ := (bind_eq_ok ..).mp test
          obtain ⟨off,add,test⟩ := (bind_eq_ok ..).mp test
          exact ⟨x,off,make,add,chainProbe wf reads valid test⟩
      · rename_i diff
        rw [ite_eq_right diff]
        exact (Result.ok_injective test).symm
    · cases Result.ok_injective body; rfl

end Lemma.Machine.GlobalBytes
