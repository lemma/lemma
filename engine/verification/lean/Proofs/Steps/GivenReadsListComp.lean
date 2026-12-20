module
public import Proofs.Steps.GivenReadsListLoop

/-! The completeness of the loop that reads the items of a supplied list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- The item `t` gave `Done` in the first pass, at a heap of `FirstSt`, with places and an outcome
that stand at `hh` for those of the derivation. -/
def CompHist (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (known : eval.given.KnownPaths)
    (s : eval.given.Sup) (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize) (xs : List ReqVal)
    (bs : List Nat) (rl : List (List Place)) (ol : List Outcome) (t : Nat) (hh : eval.heap.Heap) : Prop :=
  ∃ (u : Usize) (ht ht' : eval.heap.Heap) (r : alloc.vec.Vec eval.outcome.Place)
    (o : eval.outcome.Outcome), items.val[t]? = some u ∧ FirstSt ctx heap xs t ht ∧
    eval.given.reads_elem ctx ht memo known s e u = ok (.Done r o, ht') ∧ HeapExtends ht' hh ∧
    (∃ b, bs[t]? = some b ∧ r.val.length ≤ b) ∧
    ∃ rk ko, rl[t]? = some rk ∧ ol[t]? = some ko ∧
      DoneRep ctx.program.exprs.nodes.val hh r o rk ko

theorem compHist_mono {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {known : eval.given.KnownPaths} {bs : List Nat}
    {s : eval.given.Sup} {e : ir.syntax.Elem} {items : alloc.vec.Vec Usize} {xs : List ReqVal}
    {rl : List (List Place)} {ol : List Outcome} {t : Nat} {hh hh' : eval.heap.Heap}
    (h : CompHist ctx heap memo known s e items xs bs rl ol t hh) (hx : HeapExtends hh hh') :
    CompHist ctx heap memo known s e items xs bs rl ol t hh' := by
  obtain ⟨u, ht, ht', r, o, hu, hst, hrun, hx', hb, rk, ko, hrk, hko, hd⟩ := h
  exact ⟨u, ht, ht', r, o, hu, hst, hrun, HeapSpec.heapExtends_trans hx' hx, hb, rk, ko, hrk, hko,
    Lists.placesMono hx hd.1, Lemma.Link.HeapSpec.heapExtends_outcome hx hd.2⟩

theorem gvr_list_loop_complete (hElem : Helper.readsElem)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {known : eval.given.KnownPaths}
    {f i d lb : Usize} {e : ir.syntax.Elem}
    {items : alloc.vec.Vec Usize} {Φ : Frame} {I : Instance} {l : Nat} {E : Elem}
    {xs : List ReqVal}
    (hE : StepEnvCore ctx heap c memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hSz : SizeNodes ctx c)
    (hMem : ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m)
    (hS : SupRep ctx.program.exprs.nodes.val heap (gvrSup f i d lb e) Φ I l (.list E))
    (hel : ElemRep e E) (hdimE : GvDimElem E)
    (hit : List.Forall₂ (ReqValRep ctx.request.values.val heap) (ids items) xs)
    (hshape : Shape c I.definition l (.list E) (.list xs))
    {bs : List Nat} (hK : SeqKnown ctx heap c es I l E known bs xs)
    (hbs : bs.sum ≤ Usize.max)
    (htot2 : ReadRoom heap (topCells (.list xs)))
    (hn : xs.length ≤ stepRoom)
    (hcs : CellsSmall heap) :
    RsfCompleteC ctx c es Φ I l (.list E) (.list E) (.list xs)
      (eval.given.reads_top_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
        ctx.request.entries ctx.request.first heap memo known f i d lb e items e 0#usize) := by
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := gvr_env_parts hE
  have htot2' : heap.cells.val.length + (16 + 2 * xs.length + seqCells elemCells xs) + 64 ≤
      Usize.max := htot2
  have htot : heap.cells.val.length + seqCells elemCells xs + 64 ≤ Usize.max := by omega
  have hitl : items.val.length = xs.length := by
    have := hit.length_eq; simpa [ids] using this
  have hcall := gvr_list_call hElem hE hPd hSz hMem hS hel hdimE items.val xs bs hK
  have hreq : SeqReq ctx heap items.val xs := by
    intro k u x' hu hx'
    have := given_forall₂_getElem? hit k
    have e1 : (ids items)[k]? = some u.val := by simp [ids, hu]
    rw [e1, hx'] at this
    exact this
  intro M' rs' o' hM hd hdb
  cases hd with
  | wrong hh => exact absurd hshape hh
  | list hs hitems ho =>
    rename_i osAll
    obtain ⟨rl, hrll, hrs, hper⟩ := gvr_items_toList hitems
    subst hrs
    have hosl := gvr_items_length_eq hitems
    have hdb2 := gvr_dim_items hdimE hosl hper
    have hloop : eval.given.reads_top_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
        ctx.request.entries ctx.request.first heap memo known f i d lb e items e 0#usize ⦃ y =>
        ((∀ r ∈ rl.flatten, Memo.ofEntries es r ≠ none) →
          ∃ rs o, y.1 = .Done rs o ∧
            DoneRep ctx.program.exprs.nodes.val y.2 rs o rl.flatten o') ∧
        ((¬ ∀ r ∈ rl.flatten, Memo.ofEntries es r ≠ none) →
          ∃ q k πq, y.1 = .Need q k ∧ PlaceRep ctx.program.exprs.nodes.val y.2 q πq ∧
            ∃ pre post, rl.flatten = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
              ∀ r ∈ pre, Memo.ofEntries es r ≠ none) ⦄ := by
      unfold eval.given.reads_top_loop0
      apply loop.spec_decr_nat (measure := fun q => items.val.length - q.2.val)
        (inv := fun q => q.2.val ≤ items.val.length ∧
          (∃ rdL osL, CompSt ctx heap es elemCells bs xs rl osAll q.2.val q.1 rdL osL) ∧
          ∀ t < q.2.val, CompHist ctx heap memo known (gvrSup f i d lb e) e items xs bs rl osAll t q.1)
      · rintro ⟨h1, j⟩ ⟨hj, ⟨rdL, osL, hst⟩, hH⟩
        simp only at hj hst hH ⊢
        unfold eval.given.reads_top_loop0.body
        by_cases hlt : j.val < items.val.length
        · have hcmp : j < alloc.vec.Vec.len items := by simp [alloc.vec.Vec.len]; scalar_tac
          simp only [hcmp, ↓reduceIte]
          have hx : items.val[j.val]? = some items.val[j.val] := List.getElem?_eq_getElem hlt
          rw [Lemma.Link.HeapSpec.vec_index_ok hx]
          simp only [bind_ok]
          have hjx : j.val < xs.length := by omega
          obtain ⟨xj, hxj⟩ : ∃ xj, xs[j.val]? = some xj := ⟨_, List.getElem?_eq_getElem hjx⟩
          have ⟨hext1, hwf1, hcs1, hlen1, hrd1, hmem0, _, _⟩ := hst
          obtain ⟨rk, ko, hrk, hko, hDone, hNeed⟩ :=
            seq_step_complete hcall hreq htot hM hdb2 hper hx hxj hst
          by_cases hallk : ∀ r ∈ rk, Memo.ofEntries es r ≠ none
          · obtain ⟨r1, o1, heap1, hF, hst'⟩ := hDone hallk
            have hF' : eval.given.reads_elem
                { program := ctx.program, annotations := ctx.annotations, tables := ctx.tables,
                  request := { values := ctx.request.values, entries := ctx.request.entries,
                               first := ctx.request.first } }
                h1 memo known (gvrSup f i d lb e) e items.val[j.val] =
                ok (eval.outcome.Stepped.Done r1 o1, heap1) := hF
            have hc1 := seqCells_take_succ (w := elemCells) hxj
            have hle := seqCells_take_le elemCells xs (j.val + 1)
            obtain ⟨b, hb, hRS⟩ := hcall j.val _ xj h1 hx hxj (hreq j.val _ xj hx hxj) hext1 hwf1
              hcs1 (by unfold ReadRoom; omega)
            obtain ⟨rk2, ko2, hrk2, hko2, hsup⟩ := hper j.val xj hxj
            rw [hrk] at hrk2
            rw [hko] at hko2
            obtain rfl := Option.some.inj hrk2
            obtain rfl := Option.some.inj hko2
            obtain ⟨hd1, -⟩ := hRS.2 M' rk ko hM hsup (hdb2 _ (List.mem_of_getElem? hko))
            obtain ⟨r2, o2, heap2, hrun2, hdone2⟩ := hd1 hallk
            obtain ⟨h1e, -, -, -, hr1l, -⟩ := hRS.1 (.Done r1 o1) heap1 hF
            simp only at hrun2
            rw [hF'] at hrun2
            obtain ⟨rfl, rfl, rfl⟩ : r1 = r2 ∧ o1 = o2 ∧ heap1 = heap2 := by
              have := Prod.mk.inj (Result.ok_injective hrun2)
              cases this.1
              exact ⟨rfl, rfl, this.2⟩
            rw [hF']
            simp only [eval.given.split, bind_ok, uncurry]
            obtain ⟨j1, hj1e, hj1⟩ := s1_spec_exists
              (show (j + 1#usize) ⦃ z => z.val = j.val + 1 ⦄ by step*)
            rw [hj1e]
            simp only [bind_ok, spec_ok]
            refine ⟨⟨by omega, ⟨_, _, by rw [hj1]; exact hst'⟩, ?_⟩, by omega⟩
            intro t ht
            rw [hj1] at ht
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
            · exact compHist_mono (hH t ht) h1e
            · exact ⟨_, h1, heap1, r1, o1, hx, ⟨hext1, hwf1, hcs1, hlen1⟩, hF',
                HeapSpec.heapExtends_refl _, ⟨b, hb, hr1l⟩, rk, ko, hrk, hko, hdone2⟩
          · obtain ⟨q, kq, heap1, hF, hneed, πq, pre, post, hq, hrkp, hnone, hpre⟩ := hNeed hallk
            have hF' : eval.given.reads_elem
                { program := ctx.program, annotations := ctx.annotations, tables := ctx.tables,
                  request := { values := ctx.request.values, entries := ctx.request.entries,
                               first := ctx.request.first } }
                h1 memo known (gvrSup f i d lb e) e items.val[j.val] =
                ok (eval.outcome.Stepped.Need q kq, heap1) := hF
            rw [hF']
            simp only [eval.given.split, bind_ok, uncurry, spec_ok]
            have hdrop : rl.drop j.val = rk :: rl.drop (j.val + 1) := by
              obtain ⟨hl', heq⟩ := List.getElem?_eq_some_iff.mp hrk
              rw [List.drop_eq_getElem_cons hl', heq]
            have hsplit : rl.flatten =
                (rl.take j.val).flatten ++ rk ++ (rl.drop (j.val + 1)).flatten := by
              rw [gvr_flatten_split rl j.val, hdrop]
              simp
            refine ⟨fun hA => absurd (fun r hr => hA r (by rw [hsplit]; simp [hr])) hallk,
              fun hnA => ⟨q, j, πq, rfl, hq, (rl.take j.val).flatten ++ pre,
                post ++ (rl.drop (j.val + 1)).flatten, ?_, hnone, ?_⟩⟩
            · rw [hsplit, hrkp]; simp
            · intro r hr
              rcases List.mem_append.mp hr with h' | h'
              · exact hmem0 r h'
              · exact hpre r h'
        · have hcmp : ¬ (j < alloc.vec.Vec.len items) := by simp [alloc.vec.Vec.len]; scalar_tac
          simp only [hcmp, ↓reduceIte]
          obtain ⟨hext1, hwf1, hcs1, hlen1, -, hmem1, -, -⟩ := hst
          have hjn : j.val = xs.length := by omega
          have hrl : rl.take j.val = rl := by rw [List.take_of_length_le]; omega
          have hxt : xs.take j.val = xs := by rw [List.take_of_length_le]; omega
          rw [hxt] at hlen1
          rw [hrl] at hmem1
          have hE1 := ga_stepEnv_ext hE hext1 hwf1
          have hstab1 : ∀ (t : Nat) (u : Usize), items.val[t]? = some u →
              ∃ (r : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome),
                eval.given.reads_elem ctx h1 memo known (gvrSup f i d lb e) e u = ok (.Done r o, h1) ∧
                (∃ b, bs[t]? = some b ∧ r.val.length ≤ b) ∧
                ∃ rk ko, rl[t]? = some rk ∧ osAll[t]? = some ko ∧
                  DoneRep ctx.program.exprs.nodes.val h1 r o rk ko := by
            intro t u hu
            have htl : t < items.val.length := (List.getElem?_eq_some_iff.mp hu).1
            obtain ⟨u', ht, ht', r, o, hu', hst0, hrun0, hx0, hrep⟩ := hH t (by omega)
            rw [hu] at hu'
            obtain rfl := Option.some.inj hu'
            exact ⟨r, o, gvr_hist_stable hE hSz hMem hS hel hdimE hit hu hst0 hrun0
              hx0 hE1 (List.prefix_refl _), hrep⟩
          have hitem : ∀ (t : Nat) (u : Usize), items.val[t]? = some u →
              ∃ (r : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome),
                eval.given.reads_elem ctx h1 memo known (gvrSup f i d lb e) e u = ok (.Done r o, h1) := by
            intro t u hu
            obtain ⟨r, o, hr, -⟩ := hstab1 t u hu
            exact ⟨r, o, hr⟩
          have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
          have hstep : ∀ (t : Nat) (u : Usize) (rd : alloc.vec.Vec eval.outcome.Place)
              (os : alloc.vec.Vec eval.outcome.Outcome) (r : alloc.vec.Vec eval.outcome.Place)
              (o : eval.outcome.Outcome), items.val[t]? = some u →
              (t ≤ xs.length ∧
                List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h1) rd.val (rl.take t).flatten ∧
                List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val h1) os.val (osAll.take t) ∧
                rd.val.length ≤ (bs.take t).sum) →
              eval.given.reads_elem ctx h1 memo known (gvrSup f i d lb e) e u = ok (.Done r o, h1) →
              rd.val.length + r.val.length ≤ Usize.max ∧ os.val.length < Usize.max ∧
              ∀ (rd' : alloc.vec.Vec eval.outcome.Place) (os' : alloc.vec.Vec eval.outcome.Outcome),
                rd'.val = rd.val ++ r.val → os'.val = os.val ++ [o] →
                (t + 1 ≤ xs.length ∧
                  List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h1) rd'.val
                    (rl.take (t + 1)).flatten ∧
                  List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val h1) os'.val
                    (osAll.take (t + 1)) ∧
                  rd'.val.length ≤ (bs.take (t + 1)).sum) := by
            intro t u rd os r o hu ⟨htl, hrd, hos, hrdl⟩ hF
            obtain ⟨r0, o0, hF0, ⟨b, hb, hrb⟩, rk, ko, hrk, hko, hdr⟩ := hstab1 t u hu
            have hb1 := sum_take_succ hb
            have hb2 := sum_take_le bs (t + 1)
            rw [hF] at hF0
            obtain ⟨rfl, rfl⟩ : r = r0 ∧ o = o0 := by
              have := Prod.mk.inj (Result.ok_injective hF0)
              cases this.1
              exact ⟨rfl, rfl⟩
            have ht : t < items.val.length := (List.getElem?_eq_some_iff.mp hu).1
            have hT : rl.take (t + 1) = rl.take t ++ [rk] := by rw [List.take_add_one, hrk]; rfl
            have hT' : osAll.take (t + 1) = osAll.take t ++ [ko] := by
              rw [List.take_add_one, hko]; rfl
            refine ⟨?_, ?_, ?_⟩
            · omega
            · have h1' := hos.length_eq
              simp only [List.length_take] at h1'
              have hil : items.val.length ≤ Usize.max := by scalar_tac
              omega
            · intro rdv osv hrdv hosv
              refine ⟨by omega, ?_, ?_, by rw [hrdv, List.length_append]; omega⟩
              · rw [hrdv, hT, List.flatten_append]
                simpa using List.rel_append hrd hdr.1
              · rw [hosv, hT']
                exact List.rel_append hos (.cons hdr.2 .nil)
          obtain ⟨⟨h2, reads, os⟩, hsp, hh2, -, hrd2, hos2, -⟩ := s1_spec_exists
            (gvr_second_pass (ctx := ctx) (memo := memo) (f := f) (i := i) (d := d) (lb := lb)
              (e := e) (items := items) (hmid := h1)
              (fun t rd os => t ≤ xs.length ∧
                List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h1) rd.val (rl.take t).flatten ∧
                List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val h1) os.val (osAll.take t) ∧
                rd.val.length ≤ (bs.take t).sum)
              hitem hstep 0#usize (alloc.vec.Vec.new eval.outcome.Place)
              (alloc.vec.Vec.new eval.outcome.Outcome) (by simp)
              ⟨by simp, by simp, by simp, by simp [alloc.vec.Vec.new]⟩)
          simp only at hh2 hrd2 hos2
          rw [hh2] at hsp
          rw [hitl, List.take_of_length_le (by omega)] at hrd2
          rw [List.take_of_length_le (by omega)] at hos2
          rw [hsp]
          simp only [bind_ok]
          have hos1l : os.val.length = xs.length := by rw [← hosl]; exact hos2.length_eq
          have hfin := gvr_list_fin (γ := eval.heap.Heap × Usize) ⟨hP, hWP, hwf1, hδ, hcs1, hT⟩
            reads os (by omega) (by omega) hos2
          unfold gvrListFin at hfin
          refine spec_mono hfin ?_
          rintro r ⟨st', heap2, o, o'', rfl, rfl, hext2, hwf2, hcs2, hlen2, hrep2, hstr⟩
          have e3 : o'' = o' := Option.some.inj (hstr.symm.trans ho)
          subst e3
          dsimp only
          exact ⟨fun _ => ⟨reads, o, rfl, Lists.placesMono hext2 hrd2, hrep2⟩,
            fun hnA => absurd hmem1 hnA⟩
      · exact ⟨by simp, ⟨[], [], HeapSpec.heapExtends_refl _, hwf, hcs, by simp [seqCells],
          by simp, by simp, .nil, .nil⟩, fun t ht => by simp at ht⟩
    obtain ⟨⟨st0, heap0⟩, hy, hpost⟩ := s1_spec_exists hloop
    simp only at hpost
    constructor
    · intro hA
      obtain ⟨rs, o, hst, hdone⟩ := hpost.1 hA
      subst hst
      exact ⟨rs, o, heap0, hy, hdone⟩
    · intro hnA
      obtain ⟨q, k, πq, hst, hq, hrest⟩ := hpost.2 hnA
      subst hst
      exact ⟨q, k, heap0, πq, hy, hq, hrest⟩

end Lemma.Link
