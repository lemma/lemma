module
public import Proofs.Steps.GivenReadsListLoop

/-! Package F2-C3: the completeness of the loop that reads the items of a supplied list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

theorem gvr_list_loop_complete (hElem : Helper.readsElem)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {f i d lb : Usize} {e : ir.syntax.Elem}
    {items : alloc.vec.Vec Usize} {Φ : Frame} {I : Instance} {l : Nat} {E : Elem}
    {xs : List ReqVal}
    (hE : StepEnvCore ctx heap c L memo es) (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap.cells.val
      ({ frame := f, «instance» := i, definition := d, label := lb,
         ty := ir.syntax.Ty.List e } : eval.given.Sup) Φ I l (.list E))
    (hel : ElemRep e E) (hdimE : GvDimElem E)
    (hit : List.Forall₂ (ReqValRep ctx.request.values.val heap.cells.val) (ids items) xs)
    (hshape : Shape c I.definition l (.list E) (.list xs))
    (htot2 : heap.cells.val.length + 16 + 2 * xs.length + ReqVal.costs xs + 8 < Usize.max)
    (hn : xs.length ≤ 2 ^ 30) (hall : ∀ y ∈ xs, y.cost + 64 ≤ 2 ^ 32) (hcs : CellsSmall heap) :
    RsfCompleteC ctx c es Φ I l (.list E) (.list E) (.list xs)
      (eval.given.reads_top_loop0 ctx.program ctx.annotations ctx.request.values
        ctx.request.entries heap memo f i d lb e items e (alloc.vec.Vec.new eval.outcome.Place)
        (alloc.vec.Vec.new eval.outcome.Outcome) 0#usize) := by
  obtain ⟨hP, hWP, hwf, hδ⟩ := gvr_env_parts hE
  let hSup : eval.given.Sup := { frame := f, «instance» := i, definition := d, label := lb, ty := ir.syntax.Ty.List e }
  have htot : heap.cells.val.length + ReqVal.costs xs + 8 < Usize.max := by omega
  have hitl : items.val.length = xs.length := by
    have := hit.length_eq; simpa [ids] using this
  have hcall := gvr_list_call hElem hE hSz hMem hS hel hdimE (ids := items.val) (xs := xs)
  have hreq : SeqReq ctx heap items.val xs := by
    intro k u x' hu hx'
    have := given_forall₂_getElem? hit k
    have e1 : (ids items)[k]? = some u.val := by simp [ids, hu]
    rw [e1, hx'] at this
    exact ⟨this, hall x' (List.mem_of_getElem? hx')⟩
  intro M' rs' o' hM hd hdb
  cases hd with
  | wrong hh => exact absurd hshape hh
  | list hs hitems ho =>
    rename_i osAll
    obtain ⟨rl, hrll, hrs, hper⟩ := gvr_items_toList hitems
    subst hrs
    have hosl := gvr_items_length_eq hitems
    have hdb2 := gvr_dim_items hdimE hosl hper
    have hflat : rl.flatten.length ≤ ReqVal.costs xs := gvr_items_reads_len hitems
    have hloop : eval.given.reads_top_loop0 ctx.program ctx.annotations ctx.request.values
        ctx.request.entries heap memo f i d lb e items e (alloc.vec.Vec.new eval.outcome.Place)
        (alloc.vec.Vec.new eval.outcome.Outcome) 0#usize ⦃ y =>
        ((∀ r ∈ rl.flatten, Memo.ofEntries es r ≠ none) →
          ∃ rs o, y.1 = .Done rs o ∧
            DoneRep ctx.program.exprs.nodes.val y.2.cells.val rs o rl.flatten o') ∧
        ((¬ ∀ r ∈ rl.flatten, Memo.ofEntries es r ≠ none) →
          ∃ q πq, y.1 = .Need q ∧ PlaceRep ctx.program.exprs.nodes.val y.2.cells.val q πq ∧
            ∃ pre post, rl.flatten = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
              ∀ r ∈ pre, Memo.ofEntries es r ≠ none) ⦄ := by
      unfold eval.given.reads_top_loop0
      apply loop.spec_decr_nat (measure := fun q => items.val.length - q.2.2.2.val)
        (inv := fun q => q.2.2.2.val ≤ items.val.length ∧
          CompSt ctx heap es xs rl osAll q.2.2.2.val q.1 q.2.1.val q.2.2.1.val)
      · rintro ⟨h1, rd, os1, j⟩ ⟨hj, hst⟩
        simp only at hj hst ⊢
        unfold eval.given.reads_top_loop0.body
        by_cases hlt : j.val < items.val.length
        · have hcmp : j < alloc.vec.Vec.len items := by simp [alloc.vec.Vec.len]; scalar_tac
          simp only [hcmp, ↓reduceIte]
          have hx : items.val[j.val]? = some items.val[j.val] := List.getElem?_eq_getElem hlt
          rw [gv_index_ok hx]
          simp only [bind_ok]
          have hjx : j.val < xs.length := by omega
          obtain ⟨xj, hxj⟩ : ∃ xj, xs[j.val]? = some xj := ⟨_, List.getElem?_eq_getElem hjx⟩
          obtain ⟨rk, ko, hrk, hko, hDone, hNeed⟩ :=
            seq_step_complete hcall hreq htot hM hdb2 hper hx hxj hst
          by_cases hall : ∀ r ∈ rk, Memo.ofEntries es r ≠ none
          · obtain ⟨r1, o1, heap1, hF, hst'⟩ := hDone hall
            have hF' : eval.given.reads_elem
                { program := ctx.program, annotations := ctx.annotations,
                  request := { values := ctx.request.values, entries := ctx.request.entries } }
                h1 memo (hSup) e items.val[j.val] =
                ok (eval.outcome.Stepped.Done r1 o1, heap1) := hF
            rw [hF']
            simp only [eval.given.split, bind_ok, uncurry]
            obtain ⟨hext1, hwf1, hcs1, hlen1, hmem1, hrs1, hos1⟩ := hst'
            have hroomR : rd.val.length + r1.val.length ≤ Usize.max := by
              have h1' := hrs1.length_eq
              have h2' := congrArg List.length (gvr_flatten_split rl (j.val + 1))
              rw [List.length_append] at h2'
              have h3' : ((rl.take (j.val + 1)).flatten).length ≤ rl.flatten.length := by omega
              simp only [List.length_append] at h1'
              omega
            obtain ⟨reads1, hreads1, hv1⟩ := s1_spec_exists (gvr_append_top rd r1 hroomR)
            rw [hreads1]
            simp only [bind_ok]
            have hosl : os1.val.length < Usize.max := by
              obtain ⟨-, -, -, -, -, -, hos0⟩ := hst
              have h0 := hos0.length_eq
              simp only [List.length_take] at h0
              have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
              omega
            obtain ⟨os2, hos2e, hv2⟩ := s1_spec_exists (alloc.vec.Vec.push_spec os1 o1 hosl)
            rw [hos2e]
            simp only [bind_ok]
            obtain ⟨j1, hj1e, hj1⟩ := s1_spec_exists
              (show (j + 1#usize) ⦃ z => z.val = j.val + 1 ⦄ by step*)
            rw [hj1e]
            simp only [bind_ok, spec_ok]
            have hnew : CompSt ctx heap es xs rl osAll j1.val heap1 reads1.val os2.val := by
              rw [hj1, hv1, hv2]
              exact ⟨hext1, hwf1, hcs1, hlen1, hmem1, hrs1, hos1⟩
            exact ⟨⟨by omega, hnew⟩, by omega⟩
          · obtain ⟨q, heap1, hF, hneed, πq, pre, post, hq, hrkp, hnone, hpre⟩ := hNeed hall
            have hF' : eval.given.reads_elem
                { program := ctx.program, annotations := ctx.annotations,
                  request := { values := ctx.request.values, entries := ctx.request.entries } }
                h1 memo (hSup) e items.val[j.val] =
                ok (eval.outcome.Stepped.Need q, heap1) := hF
            rw [hF']
            simp only [eval.given.split, bind_ok, uncurry, spec_ok]
            obtain ⟨-, -, -, -, hmem0, -, -⟩ := hst
            have hlt' : j.val < rl.length := by
              have := (List.getElem?_eq_some_iff.mp hrk).1; exact this
            have hdrop : rl.drop j.val = rk :: rl.drop (j.val + 1) := by
              obtain ⟨hl', heq⟩ := List.getElem?_eq_some_iff.mp hrk
              rw [List.drop_eq_getElem_cons hl', heq]
            have hsplit : rl.flatten = (rl.take j.val).flatten ++ rk ++ (rl.drop (j.val + 1)).flatten := by
              rw [gvr_flatten_split rl j.val, hdrop]
              simp
            refine ⟨fun hA => absurd (fun r hr => hA r (by rw [hsplit]; simp [hr])) hall,
              fun hnA => ⟨q, πq, rfl, hq, (rl.take j.val).flatten ++ pre,
                post ++ (rl.drop (j.val + 1)).flatten, ?_, hnone, ?_⟩⟩
            · rw [hsplit, hrkp]; simp
            · intro r hr
              rcases List.mem_append.mp hr with h' | h'
              · exact hmem0 r h'
              · exact hpre r h'
        · have hcmp : ¬ (j < alloc.vec.Vec.len items) := by simp [alloc.vec.Vec.len]; scalar_tac
          simp only [hcmp, ↓reduceIte]
          obtain ⟨hext1, hwf1, hcs1, hlen1, hmem1, hrs1, hos1⟩ := hst
          have hjn : j.val = xs.length := by omega
          have hrl : rl.take j.val = rl := by rw [List.take_of_length_le]; omega
          have hol : osAll.take j.val = osAll := by rw [List.take_of_length_le]; omega
          have hxt : xs.take j.val = xs := by rw [List.take_of_length_le]; omega
          rw [hxt] at hlen1
          rw [hrl] at hmem1 hrs1
          rw [hol] at hos1
          have hosl1 : os1.val.length = xs.length := by rw [← hosl]; exact hos1.length_eq
          have hcge := gvr_costs_ge xs
          have hfin := gvr_list_fin ⟨hP, hWP, hwf1, hδ, hcs1⟩ rd os1 (by omega) (by omega) hos1
          unfold gvrListFin at hfin
          refine spec_mono hfin ?_
          rintro r ⟨st', heap2, o, o'', rfl, rfl, hext2, hwf2, hcs2, hlen2, hrep2, hstr⟩
          have e3 : o'' = o' := Option.some.inj (hstr.symm.trans ho)
          subst e3
          dsimp only
          refine ⟨fun hA => ⟨rd, o, rfl, Lists.placesMono hext2 hrs1, hrep2⟩, fun hnA => absurd hmem1 hnA⟩
      · exact ⟨by simp, List.prefix_refl _, hwf, hcs, by simp [ReqVal.costs], by simp, .nil, .nil⟩
    obtain ⟨⟨st0, heap0⟩, hy, hpost⟩ := s1_spec_exists hloop
    simp only at hpost
    constructor
    · intro hA
      obtain ⟨rs, o, hst, hdone⟩ := hpost.1 hA
      subst hst
      exact ⟨rs, o, heap0, hy, hdone⟩
    · intro hnA
      obtain ⟨q, πq, hst, hq, hrest⟩ := hpost.2 hnA
      subst hst
      exact ⟨q, heap0, πq, hy, hq, hrest⟩

end Lemma.Link
