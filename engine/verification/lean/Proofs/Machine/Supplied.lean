module
public import Proofs.Machine.ReadsRoom
public import Proofs.Steps.GivenArg
public import Proofs.Steps.GivenRequest
public import Proofs.Steps.ListsFound
public import Proofs.Encode.IntakePaths3

/-! `paths::supplied_value`: the value that the request supplies for a `given` that no application
binds, read without adding to the heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.Encode

/-- `supplied_value`: none when an application binds the member or the request has no key for it;
or the value of the request at the key of the member. -/
theorem supplied_value_ok {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    {place : eval.outcome.Place} {π : Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) {lu : Usize} {l : Nat}
    (hl : NatRep lu l) :
    ∃ o, eval.paths.supplied_value ctx heap place lu = ok o ∧
      match o with
      | none => π.frame.instance.argument l ≠ none ∨
          c.req (π.frame.instance.path ++ [.label l]) = none
      | some rvu => π.frame.instance.argument l = none ∧ ∃ rv key,
          c.req (π.frame.instance.path ++ [.label l]) = some rv ∧
          ReqValRep ctx.request.values.val heap rvu.val rv ∧
          PathRep heap key.val (π.frame.instance.path ++ [.label l]) ∧
          eval.request.Request.lookup ctx.request key = ok (some rvu) := by
  have hw : WfHeap ctx.program.exprs.nodes.val heap := hE.2.1.2.2.1
  have hreq : RequestRep heap ctx.request c.req := hE.1.2.2
  obtain ⟨inst, hie, hinst⟩ := Lemma.Link.s1_spec_exists (gv_frame_instance hp.1)
  obtain ⟨o, hoe, ho⟩ := Lemma.Link.s1_spec_exists (gv_instance_argument hinst lu)
  rw [hl.1] at ho
  unfold eval.paths.supplied_value
  simp only [hie, hoe, bind_ok]
  cases o with
  | some t =>
    obtain ⟨T, hT, -⟩ := ho
    refine ⟨none, by simp [core.option.Option.is_some], .inl ?_⟩
    rw [hT]
    simp
  | none =>
    simp only at ho
    obtain ⟨base, hbe, hbase⟩ := Lemma.Link.s1_spec_exists (gv_instance_path hinst)
    obtain ⟨o1, h1e, h1⟩ := Lemma.Link.s1_spec_exists
      (find_spec heap (.PathPush base (.Label lu)) hw.inv.index)
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      hbe, h1e, bind_ok]
    cases o1 with
    | none =>
      refine ⟨none, rfl, .inr ?_⟩
      cases hr : c.req (π.frame.instance.path ++ [.label l]) with
      | none => rfl
      | some x =>
        obtain ⟨i, e, he, hpe, -, -⟩ := (hreq.2.1 _ x).mp hr
        obtain ⟨p, s, hcell, hpp, hs⟩ := pathRep_snoc_inv hpe
        obtain rfl : p = base := UScalar.eq_of_val_eq (given_pathRep_inj hw hpp hbase)
        cases s with
        | Label u =>
          have hu : u = lu := UScalar.eq_of_val_eq (hs.1.trans hl.1.symm)
          subst hu
          have hv : eval.heap.view heap (.PathPush p (.Label u)) =
              ok (.PathPush p (.Label u)) :=
            (view_eq_ok_iff heap (.PathPush p (.Label u)) (.PathPush p (.Label u))).mpr
              ⟨rfl, rfl⟩
          exact absurd hv (h1 _ _ hcell)
        | Application u => exact hs.elim
        | Position u => exact hs.elim
    | some key =>
      obtain ⟨cc, hcc, hv⟩ := h1
      have hd := (view_eq_ok_iff _ _ _).mp hv
      cases cc <;> simp only [CellDraft] at hd
      obtain ⟨rfl, rfl⟩ := hd
      have hkey : PathRep heap key.val (π.frame.instance.path ++ [.label l]) :=
        .push hcc hbase hl
      obtain ⟨r, hre, hr⟩ := Lemma.Link.s1_spec_exists (given_request_lookup hw hreq hkey)
      rcases hr with ⟨rfl, hnone⟩ | ⟨v, x, rfl, hx, hsome⟩
      · exact ⟨none, hre, .inr hnone⟩
      · exact ⟨some v, hre, ho, x, key, hsome, hx, hkey, hre⟩

end Lemma.Machine
