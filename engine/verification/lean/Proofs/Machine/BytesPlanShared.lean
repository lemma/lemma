module
public import Proofs.Machine.BytesPlanFacts
public import Proofs.Query.QueryDepth

/-! The depth bound rebuilds the same definition occurrences twice, once
inside applications and once for the frame computation. A definition index
selects the very same call in each producer. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Link Lemma.Ir Lemma.Proofs
open Lemma.plan.occurrences Lemma.Link.HeapSpec

namespace Lemma.Machine.GlobalBytes

def DefinitionRows (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (oc : Chunks Occurrence) :=
  ∀ d : Usize, d.val < oc.val.length →
    ∃ row, oc.val[d.val]? = some row ∧ DefinitionBuffers rp ra d row

theorem definitionRows {rp ra P A F oc rr} (hin : PlanInputs rp ra P A)
    (call : plan.Shared.new_loop rp.exprs rp.definitions rp.measures rp.root ra rp.definitions.len
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new Bool) F 0#usize = ok (oc,rr)) :
    DefinitionRows rp ra oc := by
  unfold plan.Shared.new_loop at call
  refine QueryCanon.loop_ok_inv (fun q => q.1.val.length = q.2.2.val ∧ DefinitionRows rp ra q.1)
    (fun y => DefinitionRows rp ra y.1) ?_ ⟨by simp,by simp [DefinitionRows]⟩ call
  rintro ⟨rows,flags,d⟩ ⟨len,old⟩ r body
  dsimp only [plan.Shared.new_loop.body] at body
  dsimp only at len old
  split at body
  · rename_i lt
    have valid : d.val < P.definitions.length := by
      rw [← hin.1.1.length_eq]
      exact (vec_len_lt _ _).mp lt
    obtain ⟨row,paid,-⟩ := definitionBuffers hin (d := d) (List.getElem?_eq_getElem valid)
    rw [show definition_occurrences ⟨rp.exprs,rp.definitions,rp.measures,rp.root⟩ ra d 0#u128 =
      ok row from paid.1,bind_ok] at body
    obtain ⟨next,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨b,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨bits,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have step : j.val = d.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
    have eq := Replay.vec_push_ok_val push
    refine ⟨by simp [eq,len,step],?_⟩
    intro k hk
    rw [eq] at hk ⊢
    by_cases earlier : k.val < rows.val.length
    · rw [List.getElem?_append_left earlier]
      exact old k earlier
    · simp only [List.length_append,List.length_singleton] at hk
      have same : k = d := by scalar_tac
      subst k
      exact ⟨row,by rw [List.getElem?_append_right (by omega),len]; simp,paid⟩
  · cases Result.ok_injective body
    exact old

/-- Only the zero pass and the base pass push frame counts. Every fuel
iteration starts base with the identical empty vector and request flags.
The subsequent contributions overwrite existing slots. -/
def FrameBuffers (rp : ir.program.Program) (rows : Usize) (oc : Chunks Occurrence)
    (rr : alloc.vec.Vec Bool) (out : alloc.vec.Vec U128) :=
  plan.lengths.frames_of_all rp oc.deref rr.deref rows = ok out ∧ PushRoom out.val.length 16 ∧
  ∃ zero base, plan.lengths.frames_of_all_loop0 rp.definitions.len
      (alloc.vec.Vec.new U128) 0#usize = ok zero ∧ PushRoom zero.val.length 16 ∧
    plan.lengths.frames_of_all_loop1_loop0 rp.root rr.deref rows rp.definitions.len
      (alloc.vec.Vec.new U128) 0#usize = ok base ∧ PushRoom base.val.length 16

theorem frameBuffers {rp ra P A out} {rows : Usize} {oc : Chunks Occurrence} {rr : alloc.vec.Vec Bool} (hin : PlanInputs rp ra P A)
    (hr : NatRep rows rows.val) (occ : OccsRep rp ra P A oc.val P.definitions.length)
    (flags : List.Forall₂ (fun (b : Bool) (d : Nat) => b = true ↔ P.RequestRows A d) rr.val
      (List.range P.definitions.length))
    (call : plan.lengths.frames_of_all rp oc.deref rr.deref rows = ok out) :
    FrameBuffers rp rows oc rr out := by
  classical
  have n : rp.definitions.len.val = P.definitions.length := by simpa using hin.1.1.length_eq
  have small := hin.2.2.2.2.1.2.2.1.1.le
  obtain ⟨f,run,rel⟩ := Decide.framesOfAll_proof rp ra P A oc.deref rr.deref rows rows.val hin hr
    (by simpa using occsRep_zipIdx occ) (by simpa using flags)
  rw [call] at run
  cases Result.ok_injective run
  obtain ⟨zero,init,eq⟩ := spec_ex (fa_zero_spec rp.definitions.len (alloc.vec.Vec.new U128)
    0#usize (by simp) (by simp))
  obtain ⟨base,build,len,-⟩ := spec_ex (fa_base_spec rp.root rr.deref rows rp.definitions.len
    (fun k => decide (P.RequestRows A k)) (by
      intro k hk
      rw [n] at hk
      obtain ⟨b,hb,hrep⟩ := PremForall₂_getElem? flags k k (by simp [hk])
      rw [scopeA_deref_val,hb]
      congr 1
      exact Bool.eq_iff_iff.mpr (by simpa using hrep)))
  exact ⟨call,planPrefixes (by simpa [rel.length_eq] using small) (by decide),zero,base,init,
    planPrefixes (by simpa [eq,n] using small) (by decide),build,
    planPrefixes (len.trans_le (n.trans_le small)) (by decide)⟩

def SharedBuffers (rp : ir.program.Program) (ra : ir.annotations.Annotations) (rows : Usize)
    (sh : plan.Shared) :=
  plan.Shared.new rp ra ⟨0#usize,rows⟩ = ok sh ∧ FactBuffers rp ra sh.facts ∧
  PushRoom sh.occs.val.length chunkBytes ∧ sh.occs.val.length = rp.definitions.val.length ∧
  DefinitionRows rp ra sh.occs ∧
  ∃ rr, plan.Shared.new_loop rp.exprs rp.definitions rp.measures rp.root ra rp.definitions.len
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new Bool) sh.facts 0#usize = ok (sh.occs,rr) ∧
    PushRoom rr.val.length 1 ∧ FrameBuffers rp rows sh.occs rr sh.frames

theorem sharedBuffers {rp ra P A sh} {rows : Usize} (hin : PlanInputs rp ra P A)
    (hr : rows.val < nameLimit) (call : plan.Shared.new rp ra ⟨0#usize,rows⟩ = ok sh) :
    SharedBuffers rp ra rows sh := by
  obtain ⟨F,init,-,-,req,-⟩ := tyDec_facts rp ra P A hin
  obtain ⟨⟨oc,rr⟩,run,occ,flags⟩ := spec_ex
    (shared_loop_spec rp ra P A hin Produce.definitionOccurrences_proof F req)
  have built := call
  unfold plan.Shared.new at built
  simp only [init,run,bind_ok] at built
  obtain ⟨fr,frames,last⟩ := (bind_eq_ok ..).mp built
  cases Result.ok_injective last
  have len : oc.val.length = P.definitions.length := by simpa using occ.length_eq
  have small := hin.2.2.2.2.1.2.2.1.1.le
  exact ⟨call,factBuffers hin init,planPrefixes (len.trans_le small) (by decide),
    len.trans hin.1.1.length_eq.symm,definitionRows hin run,rr,run,
    planPrefixes (by simpa [flags.length_eq] using small) (by decide),
    frameBuffers hin ⟨rfl,hr⟩ occ flags frames⟩

def EntryDepthBuffers (ctx : eval.context.Ctx) (rows depth : Usize) :=
  eval.depth_limit ctx rows = ok depth ∧
  ∃ b sh, plan.bound_of ctx.program ctx.annotations rows = ok b ∧ depth.val = b.val ∧
    SharedBuffers ctx.program ctx.annotations rows sh ∧
    plan.bound.program_bound ctx.program sh.occs.deref sh.frames.deref = ok b

theorem entryDepthBuffers {ctx : eval.context.Ctx} {P A} {rows depth : Usize}
    (hin : PlanInputs ctx.program ctx.annotations P A) (hr : rows.val < nameLimit)
    (hl : P.bound A rows.val ≤ longest) (call : eval.depth_limit ctx rows = ok depth)
    (eq : depth.val = P.bound A rows.val) :
    EntryDepthBuffers ctx rows depth := by
  obtain ⟨b,run,value⟩ := QueryTop.bound_of_spec hin rows hr
  refine ⟨call,b,?_⟩
  have bound := run
  unfold plan.bound_of at bound
  obtain ⟨sh,init,last⟩ := (bind_eq_ok ..).mp bound
  have cap : longest ≤ planCap := by decide
  exact ⟨sh,run,eq.trans ((Nat.min_eq_left (hl.trans cap)).symm.trans value.symm),
    sharedBuffers hin hr init,last⟩

end Lemma.Machine.GlobalBytes
