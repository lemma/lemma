module
public import Proofs.Steps.KeyedSearch

/-! Indexed lookup selects the same stored instance under every successful
allocation history. Only a miss needs a copy of the key IDs. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Link Lemma.Link.Lists Lemma.Link.Merge

namespace Lemma.Proofs

open Lemma.Ir Ir.Execution

def ProbeRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (c : Ctx) (Φ : Frame) (xs : List Value) : eval.keyed.Probe → Prop
  | .Undefined => lookupOut c Φ xs = none
  | .Miss => 1 ≤ xs.length ∧ lookupOut c Φ xs = some (c.raise Φ (.match_ (xs.drop 1)))
  | .Instance i => ∃ a, InstanceRep nodes heap i.val a ∧ lookupOut c Φ xs = some (.val (.inst a))

theorem kd_probe_exists {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (c : Ctx) (Φ : Frame) (vs : Slice Usize) (xs : List Value)
    (hwf : WfHeap nodes heap) (hsm : CellsSmall heap)
    (hvs : ValuesRep nodes heap vs xs)
    (hD : ∀ rows vs', xs = .keyed rows :: vs' → Distinct rows)
    (typedParts : ∀ rows vs', xs = .keyed rows :: vs' → Lemma.Link.RowsKeyParts rows) :
    ∃ choice, ProbeRep nodes heap c Φ xs choice ∧
      ∀ {M : Type} {host : SortHost M} {prior : List Event} {state : M},
        host.Live 0 prior state → eval.keyed.probe host.limbs heap vs state ⦃ r =>
          host.Post 0 prior (· = choice) r ⦄ := by
  obtain ⟨b,empty,hb⟩ := spec_imp_exists (core.slice.Slice.is_empty_spec vs)
  cases xs with
  | nil =>
    have h0 : vs.val = [] := by
      have := hvs.length_eq; simpa using this
    have hb' : b = true := by rw [hb]; simp [h0]
    refine ⟨.Undefined,rfl,?_⟩
    intro M host prior state live
    simp only [bind_ok, ↓reduceIte,spec_ok,eval.keyed.probe,empty,hb',SortHost.Post,live,and_self]
  | cons x xs' =>
    have hl1 : vs.val.length = xs'.length + 1 := by simpa using hvs.length_eq
    have hb' : b = false := by
      have : ¬ (vs.length = 0) := by
        show ¬ vs.val.length = 0
        omega
      simpa [this] using hb
    obtain ⟨i0,first,hi0⟩ := spec_imp_exists (Slice.index_usize_spec vs 0#usize
      (by simp [hl1]))
    have hv0 : ValueRep nodes heap i0.val x := by
      obtain ⟨_, h⟩ := kd_forall₂_getElem hvs (j := 0) (by simp [hl1])
      simpa [hi0] using h
    cases hv0 with
    | bool h | num h | amt h | text h | range h | list h | inst h =>
      refine ⟨.Undefined,rfl,?_⟩
      intro M host prior state live
      simp only [bind_ok, Bool.false_eq_true,↓reduceIte,spec_ok,eval.keyed.probe,empty,hb',first,kd_index_cell _ _ h,SortHost.Post,live,and_self]
    | @keyed _ sp sv rl h hs hsv hr =>
      have hDl : Distinct rl := hD rl xs' rfl
      have rowParts : Lemma.Link.RowsKeyParts rl := typedParts rl xs' rfl
      obtain ⟨keys,tail,hkeys⟩ := spec_imp_exists (kd_slice_tail_spec vs (by omega))
      have hkv : List.Forall₂ (ValueRep nodes heap)
          (keys.val.map (·.val)) xs' := by
        rw [hkeys]
        have := kd_forall₂_drop hvs 1
        simpa [List.map_drop] using this
      obtain ⟨o,scalar,ho⟩ := spec_imp_exists (scalar_keys_spec keys xs' hkv)
      have readKeys : core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Usize) vs
          { start := 1#usize, «end» := Slice.len vs } = ok keys := tail
      cases o with
      | false =>
        have no : xs'.mapM scOf = none := by cases eq : xs'.mapM scOf <;> simp_all
        refine ⟨.Undefined,by simp [ProbeRep,lookupOut,no],?_⟩
        intro M host prior state live
        simp only [bind_ok, Bool.false_eq_true,↓reduceIte,spec_ok,eval.keyed.probe,empty,hb',first,kd_index_cell _ _ h,readKeys,scalar,SortHost.Post,live,and_self]
      | true =>
        obtain ⟨t,ht⟩ := ho.mp rfl
        have hLA : LookupsAgree heap := hwf.lookups
        obtain ⟨j, L, rs, ws, hkj, hLj, hrs, hws, hki⟩ := hLA.2.2 i0.val sp sv h
        obtain ⟨o1,lookup,ho1⟩ := spec_imp_exists
          (TableSpec.get_spec heap.lookup_of (i0, 0#usize, 0#usize) hLA.1)
        have ho1 : o1.map (·.val) = keyGet heap.lookup_of i0.val 0 0 := ho1
        rw [hkj] at ho1
        cases o1 with
        | none => simp at ho1
        | some at0 =>
          simp only [Option.map_some, Option.some.injEq] at ho1
          have hjl : j < heap.lookups.val.length := (List.getElem?_eq_some_iff.mp hLj).1
          obtain ⟨ki,fetch,hki'⟩ := spec_imp_exists
            (alloc.vec.Vec.index_usize_spec heap.lookups at0 (by show at0.val < heap.lookups.val.length; omega))
          have hkiL : ki = L := by
            have hL2 := hLj
            rw [← ho1, List.getElem?_eq_getElem (by omega)] at hL2
            rw [hki']
            exact Option.some.inj hL2
          subst hkiL
          obtain ⟨rs', hrs', hrsv⟩ := spec_imp_exists (rows_of_spec heap sp hs)
          rw [hrs] at hrs'
          obtain rfl := Result.ok_injective hrs'
          obtain ⟨ws', hws', hwsv⟩ := spec_imp_exists (ids_of_spec heap sv hsv)
          rw [hws] at hws'
          obtain rfl := Result.ok_injective hws'
          have hr1 : RowsRep nodes heap (ws.val.map (·.val)) rs.val rl := by
            rw [hrsv, hwsv]; exact hr
          have hsmall : rs.val.length ≤ stepRoom := by
            have := hsm _ (List.mem_of_getElem? h)
            simp only [CellSmall] at this
            rw [hrsv, HeapSpec.spanOf_length hs]
            exact this.1
          have hroom : rs.val.length + 2 ≤ Usize.max := by
            have : 4294967295 ≤ Usize.max := by scalar_tac
            omega
          obtain ⟨L', hL', hidx⟩ := spec_imp_exists
            (kd_keyed_index_spec heap rs ws rl hr1 rowParts hroom)
          rw [hki] at hL'
          obtain rfl := Result.ok_injective hL'
          have hsc := kd_mapM_scOf ht
          obtain ⟨selected,-,hit,miss⟩ := SortHost.result (kd_find_row_spec heap rs ws rl hr1 ki
            hidx keys xs' hkv t rowParts hsc hDl (SortHost.begin_call (prior := []) (s := ()) trivial))
          have select : ∀ {M : Type} {host : SortHost M} {prior : List Event} {state : M},
              host.Live 0 prior state → eval.keyed.find_row host.limbs heap ki rs ws keys state
                ⦃ r => host.Post 0 prior (· = selected) r ⦄ := by
            intro M host prior state live
            apply spec_mono (kd_find_row_spec heap rs ws rl hr1 ki hidx keys xs' hkv t rowParts hsc hDl live)
            rintro ⟨r,s⟩ post
            cases r with
            | Err reason => exact post
            | Ok row =>
            obtain ⟨paid,hit',miss'⟩ := post
            refine ⟨paid,?_⟩
            have len := kd_rowsRep_length hr1
            cases selected with
            | none =>
              cases row with
              | none => rfl
              | some i =>
                obtain ⟨lt,match'⟩ := hit' i rfl
                exact (miss rfl i.val (by omega) match').elim
            | some j =>
              obtain ⟨lt,matchj⟩ := hit j rfl
              cases row with
              | none => exact (miss' rfl j.val (by omega) matchj).elim
              | some i =>
                obtain ⟨lt',matchi⟩ := hit' i rfl
                have eq : i.val = j.val := by
                  by_contra ne
                  exact kd_distinct_ne hDl ne (by omega) (by omega) ⟨t,matchi,matchj⟩
                rw [UScalar.eq_of_val_eq eq]
          cases selected
          case' none =>
            refine ⟨.Miss,?_,?_⟩
            · simp [ProbeRep,lookupOut,ht,kd_lookup_none rl t (miss rfl)]
          case' some row =>
            obtain ⟨hrow,hmatch⟩ := hit row rfl
            obtain ⟨I,ks0,hrl,hI,-,-⟩ := kd_rowsRep_get hr1 row.val hrow
            obtain ⟨hh,hch⟩ := kd_lookup_choose rl hDl t row.val I ks0 hrl hmatch
            refine ⟨.Instance rs.val[row.val].instance,⟨I,hI,?_⟩,?_⟩
            · simp only [lookupOut,ht,Option.map_some,dite_eq_left hh,hch]
          all_goals
            intro M host prior state live
            obtain ⟨⟨res,s⟩,found,post⟩ := spec_imp_exists (select live)
            simp only [eval.keyed.probe,empty,hb',Bool.false_eq_true,↓reduceIte,bind_ok,first,
              kd_index_cell _ _ h,readKeys,scalar,lookup]
            simp only [alloc.vec.Vec.index_slice_index,
              fetch,hrs,hws,bind_ok,found,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
            cases res with
            | Err reason =>
              simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from,SortHost.Post] using post
            | Ok val =>
            obtain ⟨next,hval⟩ := post
            simp only [hval,bind_ok]
            first
            | exact (spec_ok _).mpr ⟨next,rfl⟩
            | step as ⟨r,hr⟩
              exact ⟨next,by rw [hr]⟩

/-- THE SPEC of `lookup_out`: the instance of the row of the table whose key matches the values,
or the violation `match_`. The table has distinct rows with the same sequence of typed parts
in each key. -/
theorem kd_lookup_out_spec (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (frame : Usize) (Φ : Frame) (vs : Slice Usize) (xs : List Value)
    (hpe : PureEnv ctx heap c)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) (hxl : xs.length ≤ heapRoom)
    (hD : ∀ rows vs', xs = .keyed rows :: vs' → Distinct rows)
    (typedParts : ∀ rows vs', xs = .keyed rows :: vs' → Lemma.Link.RowsKeyParts rows) :
    eval.keyed.lookup_out ctx heap frame vs ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 3 ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (lookupOut c Φ xs) ⦄ := by
  have hwf : WfHeap ctx.program.exprs.nodes.val heap := hpe.2.2.1
  have hroomH : HeapStepRoom heap := hpe.2.2.2.2.1
  have hsm : CellsSmall heap := hpe.2.2.2.2.2.1
  have hlen : heap.cells.val.length + 2 < Usize.max := by have := hroomH.slack; omega
  have hgrew0 : Grew ctx.program.exprs.nodes.val heap heap 3 := (Grew.refl hwf).mono (by omega)
  unfold eval.keyed.lookup_out
  obtain ⟨choice,rep,run⟩ := kd_probe_exists heap c Φ vs xs hwf hsm hvs hD typedParts
  obtain ⟨alt,result,equal⟩ := SortHost.result (run (SortHost.begin_call (prior := []) (s := ()) trivial))
  subst alt
  simp only [SortHost.direct] at result
  simp only [result,uncurry,bind_ok]
  cases choice with
  | Undefined =>
    change lookupOut c Φ xs = none at rep
    rw [rep,spec_ok]
    exact ⟨hgrew0,trivial⟩
  | Instance i =>
    obtain ⟨I,hI,value⟩ := rep
    rw [value]
    step with value_inst_spec heap i I hwf (by omega) hI as ⟨i1, heap1, hg1, hv1⟩
    exact ⟨hg1.mono (by omega), (show OutcomeRep _ _ _ _ from .val hv1)⟩
  | Miss =>
    obtain ⟨len,miss⟩ := rep
    have same := hvs.length_eq
    simp only [List.length_map] at same
    rw [miss]
    step with kd_slice_tail_spec vs (by omega) as ⟨keys,hkeys⟩
    step with kd_copy_ids_spec keys as ⟨v1,hv1⟩
    have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
        (eval.heap.Requirement.Match v1) (.match_ (xs.drop 1)) := by
      show List.Forall₂ _ (ids v1) (xs.drop 1)
      unfold ids
      rw [hv1,hkeys]
      simpa [List.map_drop] using kd_forall₂_drop hvs 1
    obtain ⟨o1,heap1,raised,hg1,hout⟩ := kdRaise1_proof ctx heap c frame Φ _ _ hpe hΦ hreq
      (by simp only [HeapSpec.ReqSmall, HeapSpec.reqValueLens, List.mem_singleton,
        forall_eq, List.length_drop]; omega)
    rw [raised]
    simp only [uncurry,bind_ok,spec_ok]
    exact ⟨hg1,(show OutcomeRep _ _ _ _ from hout)⟩

end Lemma.Proofs
