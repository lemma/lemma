module
public import Proofs.Paths.Below

/-! The facts of any path (`Paths::at`): it finds the nearest path above whose facts are held, and
holds the facts of every path from there down to the path. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.PathsSpec

open Lemma.Ir Lemma.Link Lemma.Link.Encode Lemma.Link.HeapSpec

/-- Distinct numbers below a bound are no more than the bound. -/
theorem held_length_le {L : Nat} {ps : List Usize} (hn : ps.Nodup)
    (hlt : ∀ p ∈ ps, p.val < L) : ps.length ≤ L := by
  have hn' : (ps.map (·.val)).Nodup :=
    hn.map (fun a b h => UScalar.eq_of_val_eq h)
  have hsub : ps.map (·.val) ⊆ List.range L := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hlt p hp)
  have := (List.subperm_of_subset hn' hsub).length_le
  simpa using this

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
  {c : Ctx} {ps : List Usize}

/-- The loop of `Paths::at`: from the nearest path above that is held, it holds the facts of every
path of the way down. -/
theorem at_loop_spec {M : Type} {ops : eval.paths.PathBuffer M}
    {limit : Nat} (model : PathModel ops limit) (bound : heap.cells.val.length ≤ limit)
    {state : M} (active : model.live state) (E : PEnv nodes ctx heap c) (root : Usize) (key : Key)
    (steps : alloc.vec.Vec (Usize × Usize × eval.heap.Seg)) (hway : WayRep heap key steps.val)
    (pi : eval.paths.PathIndex) (v : alloc.vec.Vec eval.paths.PathFacts) (k : Usize)
    (I : PathsInv ctx heap c { root := root, index := pi, facts := v } ps)
    (hnot : ∀ st ∈ steps.val, st.1 ∉ ps) (p0 : Usize) (hk : ps[k.val]? = some p0)
    (hp0 : PathRep heap p0.val (key.take (key.length - steps.val.length)))
    (hlast : ∀ st, steps.val.getLast? = some st → st.2.1 = p0) :
    eval.paths.Paths.read_path_loop0 ops ⟨root,pi,v⟩ ctx.program ctx.annotations ctx.tables
      ctx.request heap state k steps steps.len (.Ok ()) ⦃ r => match r.2.2.2 with
        | .Err reason => model.stopped r.2.1 reason
        | .Ok _ => model.live r.2.1 ∧
          eval.paths.Paths.read_path_loop0 plainPaths ⟨root,pi,v⟩ ctx.program ctx.annotations
            ctx.tables ctx.request heap () k steps steps.len (.Ok ()) =
              ok (r.1,(),r.2.2.1,.Ok ()) ∧
          ∃ ps' p, PathsInv ctx heap c r.1 ps' ∧
          ps ⊆ ps' ∧ ps'[r.2.2.1.val]? = some p ∧ PathRep heap p.val key ⦄ := by
  unfold eval.paths.Paths.read_path_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : eval.paths.Paths × M × Usize × Usize ×
      core.result.Result Unit eval.storage.Stop) => q.2.2.2.1.val)
    (inv := fun q => match q.2.2.2.2 with
      | .Err reason => model.stopped q.2.1 reason
      | .Ok _ => model.live q.2.1 ∧
        eval.paths.Paths.read_path_loop0 plainPaths ⟨root,pi,v⟩ ctx.program ctx.annotations
            ctx.tables ctx.request heap () k steps steps.len (.Ok ()) =
          eval.paths.Paths.read_path_loop0 plainPaths q.1 ctx.program ctx.annotations
            ctx.tables ctx.request heap () q.2.2.1 steps q.2.2.2.1 (.Ok ()) ∧
        ∃ ps' p,
        PathsInv ctx heap c q.1 ps' ∧ ps ⊆ ps' ∧
        q.2.2.2.1.val ≤ steps.val.length ∧ ps'[q.2.2.1.val]? = some p ∧
        PathRep heap p.val (key.take (key.length - q.2.2.2.1.val)) ∧
        (∀ st, steps.val[q.2.2.2.1.val - 1]? = some st → 0 < q.2.2.2.1.val → st.2.1 = p) ∧
        ∀ i st, i < q.2.2.2.1.val → steps.val[i]? = some st → st.1 ∉ ps')
  · rintro ⟨⟨root1,pi1,v1⟩,host,k1,i1,stored⟩ inv
    unfold eval.paths.Paths.read_path_loop0.body
    cases stored
    case Err =>
      simp only at inv ⊢
      split <;> simpa [uncurry] using inv
    obtain ⟨valid,run,ps',p,I',hsub,hle,hk1,hp,hlink,hnot'⟩ := inv
    simp only at run hle hk1 hp hlink hnot' ⊢
    have I' : PathsInv ctx heap c { root := root1, index := pi1, facts := v1 } ps' := I'
    have hlen : v1.val.length = ps'.length := I'.len
    by_cases hpos : i1 > 0#usize
    · simp only [hpos, ↓reduceIte,uncurry,bind_ok]
      have hpos' : 0 < i1.val := by scalar_tac
      obtain ⟨i2,previous,hi2⟩ := spec_imp_exists
        (UScalar.sub_spec (x := i1) (y := 1#usize) (by scalar_tac))
      rw [previous,bind_ok]
      have hi2' : i2.val = i1.val - 1 := by scalar_tac
      have hi2lt : i2.val < steps.val.length := by omega
      step as ⟨p1, before, s, hste⟩
      have hst : steps.val[i2.val]? = some (p1, before, s) := by
        rw [List.getElem?_eq_getElem hi2lt, hste]
      obtain ⟨a1, a2, a3, ⟨g, hg, hsg⟩, a5, a6⟩ := hway.2 i2.val (p1, before, s) hst
      simp only at a1 a2 a3 hg hsg a5 a6 ⊢
      have hbp : before = p := hlink (p1, before, s) (by rw [← hi2']; exact hst) hpos'
      subst hbp
      have hkl := hway.1
      have e1 : key.length - (i2.val + 1) = key.length - i1.val := by omega
      have e2 : key.length - i2.val = (key.length - i1.val) + 1 := by omega
      rw [e1] at hg
      have hkt : key.take (key.length - i2.val) = key.take (key.length - i1.val) ++ [g] := by
        rw [e2, List.take_add_one, hg]; rfl
      obtain ⟨f,below,hf⟩ := spec_imp_exists (below_spec E I' k1 before s _ g hk1 hp hsg)
      rw [below,bind_ok]
      have hp1not : p1 ∉ ps' := hnot' i2.val _ (by omega) hst
      have held : ps'.length + 1 ≤ heap.cells.val.length := by
        have hnd : (p1 :: ps').Nodup := List.nodup_cons.mpr ⟨hp1not, I'.ix.nodup⟩
        have := held_length_le (L := heap.cells.val.length) hnd (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Lemma.Link.PathRep.lt a1
          · obtain ⟨kx, hkx⟩ := I'.rep x hx
            exact Lemma.Link.PathRep.lt hkx)
        exact this
      have hroom : ps'.length + 1 ≤ Usize.max := held.trans heap.cells.property
      have hv : (alloc.vec.Vec.len v1).val = ps'.length := by
        rw [alloc.vec.Vec.len_val]; exact hlen
      obtain ⟨⟨added,pi2⟩,inserted,yes,hix⟩ := spec_imp_exists
        (ix_insert I'.ix p1 (alloc.vec.Vec.len v1) hp1not hroom hv)
      change added = true at yes
      subst added
      obtain ⟨v2, hv2e, hv2⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec v1 f (by scalar_tac))
      refine spec_bind (model.remember host ⟨root1,pi1,v1⟩ p1 f pi2 v2 valid
        (by simp only; omega) (by simp only; omega) ⟨_,I'.ix,I'.len⟩ inserted hv2e) ?_
      rintro ⟨stored,next,out⟩ checked
      cases stored
      case Err =>
        simp only [uncurry,spec_ok]
        exact ⟨checked, by omega⟩
      obtain ⟨alive,rfl⟩ := checked
      simp only [uncurry,spec_ok]
      refine ⟨⟨alive, ?_, ps' ++ [p1], p1, ?_, fun x hx => List.mem_append_left _ (hsub hx), by omega,
        by rw [hv]; simp, a1, ?_, ?_⟩, by omega⟩
      · rw [run]
        conv => lhs; rw [eval.paths.Paths.read_path_loop0,Cursor.cursor_loop_eq]
        simp only [eval.paths.Paths.read_path_loop0.body,hpos,ite_true,previous,vec_index_ok hst,
          below,plainPaths,plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer.remember,
          inserted,hv2e,bind_ok,uncurry]
        rfl
      · refine ⟨I'.root, hix, by rw [hv2]; simp [hlen],
          fun _ => List.mem_append_left _ (I'.zero (by rintro rfl; simp at hk1)), ?_, ?_, ?_⟩
        · intro i x f' hi hf' k' hk'
          by_cases hil : i < ps'.length
          · rw [List.getElem?_append_left hil] at hi
            have hf'' : v1.val[i]? = some f' := by
              have : v2.val[i]? = some f' := hf'
              rw [hv2, List.getElem?_append_left (by rw [hlen]; exact hil)] at this
              exact this
            exact I'.facts i x f' hi hf'' k' hk'
          · have hie : i = ps'.length := by
              have := (List.getElem?_eq_some_iff.mp hi).1
              simp at this; omega
            subst hie
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hi
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            have hf'' : v2.val[v1.val.length]? = some f' := by rw [hlen]; exact hf'
            rw [hv2, List.getElem?_append_right (le_refl _), Nat.sub_self] at hf''
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hf''
            subst hf''
            obtain rfl := given_pathRep_functional hk' a1
            rw [hkt]
            exact hf
        · intro x hx before' s' hc
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_left _ (I'.closed x hx before' s' hc)
          · simp only [List.mem_singleton] at hx
            subst hx
            rw [a3] at hc
            simp only [Option.some.injEq, eval.heap.Cell.PathPush.injEq] at hc
            rw [← hc.1]
            exact List.mem_append_left _ (List.mem_of_getElem? hk1)
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact I'.rep x hx
          · simp only [List.mem_singleton] at hx
            subst hx
            exact ⟨_, a1⟩
      · intro st' hst' hpos2
        obtain ⟨-, -, -, -, -, b6⟩ := hway.2 (i2.val - 1) st' hst'
        have := b6 (p1, before, s) (by rw [← hst]; congr 1; omega)
        exact this.symm
      · intro i st hi hsti hmem
        rcases List.mem_append.mp hmem with h | h
        · exact hnot' i st (by omega) hsti h
        · simp only [List.mem_singleton] at h
          exact hway.ne hi hsti hst h.symm
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hz : i1.val = 0 := by scalar_tac
      rw [hz, Nat.sub_zero, List.take_length] at hp
      refine ⟨valid,?_,ps', p, I', hsub, hk1, hp⟩
      change eval.paths.Paths.read_path_loop0 plainPaths ⟨root,pi,v⟩ ctx.program ctx.annotations ctx.tables ctx.request heap () k steps steps.len (.Ok ()) = _
      rw [run,eval.paths.Paths.read_path_loop0,Cursor.cursor_loop_eq]
      simp only [eval.paths.Paths.read_path_loop0.body,hpos,ite_false,bind_ok]
  · refine ⟨active,rfl,ps, p0, I, fun x hx => hx, by simp, hk, by simpa using hp0, ?_, ?_⟩
    · intro st hst _
      refine hlast st ?_
      rw [List.getLast?_eq_getElem?]
      simpa using hst
    · intro i st _ hst
      exact hnot st (List.mem_of_getElem? hst)

/-- `Paths::at`: the facts of a path, and the facts held after it, which keep those held before and
hold those of the path. -/
theorem read_path_spec {M : Type} {ops : eval.paths.PathBuffer M}
    {limit : Nat} (model : PathModel ops limit) (bound : heap.cells.val.length ≤ limit)
    {state : M} (active : model.live state) (E : PEnv nodes ctx heap c) {paths : eval.paths.Paths}
    (I : PathsInv ctx heap c paths ps) (path : Usize) (key : Key)
    (hp : PathRep heap path.val key) :
    eval.paths.Paths.read_path ops paths ctx heap path state ⦃ r => match r.1 with
    | .Err reason => model.stopped r.2.2 reason
    | .Ok fact => model.live r.2.2 ∧
      eval.paths.Paths.read_path plainPaths paths ctx heap path () = ok (.Ok fact,r.2.1,()) ∧ FactsRep c heap fact key ∧
      ∃ ps', PathsInv ctx heap c r.2.1 ps' ∧ ps ⊆ ps' ∧ (path ∈ ps' ∨ path = 0#usize) ⦄ := by
  unfold eval.paths.Paths.read_path
  by_cases h0 : path = 0#usize
  · simp only [h0, ↓reduceIte]
    subst h0
    have hk0 : key = [] := pathRep_zero E.hw.1 (by simpa using hp)
    subst hk0
    obtain ⟨pf,get,hpf⟩ := spec_imp_exists (empty_spec E I.root)
    simp only [get,bind_ok]
    simp only [spec_ok]
    exact ⟨active,trivial,hpf, ps, I, fun x hx => hx, by simp⟩
  · simp only [h0, ↓reduceIte]
    have hemp : alloc.vec.Vec.is_empty paths.facts = ok (decide (paths.facts.length = 0)) := rfl
    simp only [hemp, bind_ok]
    have ready : ∀ {s : M} {cache : eval.paths.Paths} {ps1 : List Usize},
        model.live s → PathsInv ctx heap c cache ps1 → 0#usize ∈ ps1 →
        eval.paths.ascend_to_known ops heap cache.index 0#usize path s ⦃ r =>
          match r.1 with
          | .Err reason => model.stopped r.2 reason
          | .Ok pair => model.live r.2 ∧
            eval.paths.ascend_to_known plainPaths heap cache.index 0#usize path () = ok (.Ok pair,()) ∧ WayRep heap key pair.2.val ∧
            (∀ st ∈ pair.2.val, st.1 ∉ ps1) ∧ ∃ p0, ps1[pair.1.val]? = some p0 ∧
            PathRep heap p0.val (key.take (key.length - pair.2.val.length)) ∧
            match pair.2.val.getLast? with
            | none => p0 = path
            | some st => st.2.1 = p0 ⦄ := by
      intro s cache ps1 alive inv held
      exact ascend_spec model alive E.hw (· ∈ ps1) (fun p i => ps1[i.val]? = some p)
        (ix_get inv.ix) held path key hp bound
    by_cases he : paths.facts.length = 0
    case' pos =>
      simp only [he, decide_true, ↓reduceIte]
      have hl0 : paths.facts.val.length = 0 := he
      have hps : ps = [] := List.length_eq_zero_iff.mp (by rw [← I.len]; exact hl0)
      subst hps
      obtain ⟨none1,get,hn1⟩ := spec_imp_exists (empty_spec E I.root)
      simp only [get,bind_ok]
      obtain ⟨⟨added,pi1⟩,inserted,yes,hix⟩ := spec_imp_exists
        (ix_insert I.ix 0#usize paths.facts.len (by simp) (by simp; scalar_tac) (by simpa using hl0))
      change added = true at yes
      subst added
      obtain ⟨v1,hv1e,hv1⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec paths.facts none1 (by scalar_tac))
      refine spec_bind (model.remember state paths 0#usize none1 pi1 v1 active
        (by scalar_tac) (by have := PathRep.lt hp; omega) ⟨_,I.ix,I.len⟩ inserted hv1e) ?_
      rintro ⟨decision,next,out⟩ checked
      cases decision
      case Err =>
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using checked
      obtain ⟨alive,rfl⟩ := checked
      simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok]
      have stored : plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer.remember () paths 0#usize none1 =
          ok (.Ok (),(),{paths with index := pi1, facts := v1}) := by
        simp [plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer.remember,
          inserted,hv1e,uncurry]
      simp only [stored,uncurry,bind_ok]
      have hfe : paths.facts.val = [] := List.length_eq_zero_iff.mp hl0
      rw [hfe] at hv1
      have I1 : PathsInv ctx heap c ⟨paths.root, pi1, v1⟩ [0#usize] := by
        refine ⟨I.root, hix, by rw [hv1]; rfl, fun _ => by simp, ?_, ?_, ?_⟩
        · intro i p f hi hf k hk
          cases i with
          | succ n => simp at hi
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            have hf' : v1.val[0]? = some f := hf
            rw [hv1] at hf'
            simp only [List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hf'
            subst hf'
            have hk0 : k = [] := pathRep_zero E.hw.1 (by simpa using hk)
            subst hk0
            exact hn1
        · intro p hp' before s hc
          simp only [List.mem_singleton] at hp'
          subst hp'
          have := E.hw.1
          rw [show (0#usize : Usize).val = 0 from rfl] at hc
          rw [this] at hc
          cases hc
        · intro p hp'
          simp only [List.mem_singleton] at hp'
          subst hp'
          exact ⟨[], PathRep.nil E.hw.1⟩
      have hsub1 : ([] : List Usize) ⊆ [0#usize] := by simp
      refine spec_bind (ready alive I1 (by simp)) ?_
    case' neg =>
      simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
      have I1 := I
      have hsub1 : ps ⊆ ps := fun _ h => h
      refine spec_bind (ready active I1 (I.zero (by
        rintro rfl
        exact he (by have := I.len; simpa using this)))) ?_
    all_goals
      rintro ⟨found,host⟩ post
      cases found
      case Err =>
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using post
      rename_i pair
      obtain ⟨k,steps⟩ := pair
      obtain ⟨valid,ascended,hway,hnot,p0,hk,hp0,hlast⟩ := post
      simp only at hway hnot hk hp0 hlast
      simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok]
      refine spec_bind (at_loop_spec model bound valid E _ key steps hway _ _ k I1 hnot p0 hk hp0
        (fun st h => by rw [h] at hlast; exact hlast)) ?_
      rintro ⟨⟨root2,pi2,v2⟩,host2,k1,stored⟩ final
      cases stored
      case Err =>
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using final
      obtain ⟨alive2,down,ps',p,I',hsub',hk1,hpp⟩ := final
      simp only at hk1
      have hi : k1.val < v2.val.length := by
        rw [show v2.val.length = ps'.length from I'.len]
        exact (List.getElem?_eq_some_iff.mp hk1).1
      simp only [uncurry,bind_ok]
      rw [vec_index_ok (List.getElem?_eq_getElem hi), bind_ok]
      simp only [spec_ok]
      have hpe : p = path := UScalar.eq_of_val_eq (E.hw.2.2.1 _ _ key hpp hp)
      refine ⟨alive2,?_,I'.facts k1.val p _ hk1 (List.getElem?_eq_getElem hi) key hpp, ps', I',
        fun x hx => hsub' (hsub1 hx), .inl (hpe ▸ List.mem_of_getElem? hk1)⟩
      simp only at ascended down
      simp only [ascended,uncurry,bind_ok]
      first
      | rw [down]
      | have loops : @eval.paths.Paths.read_path_loop1 = @eval.paths.Paths.read_path_loop0 := rfl
        rw [loops]
        simp only [down]
      simp only [uncurry,bind_ok,vec_index_ok (List.getElem?_eq_getElem hi)]

/-- `Paths::at`: the facts of a path, and the facts held after it, which keep those held before and
hold those of the path. -/
theorem at_spec (E : PEnv nodes ctx heap c) {paths : eval.paths.Paths}
    (I : PathsInv ctx heap c paths ps) (path : Usize) (key : Key)
    (hp : PathRep heap path.val key) :
    eval.paths.Paths.at paths ctx heap path ⦃ r => FactsRep c heap r.1 key ∧
      ∃ ps', PathsInv ctx heap c r.2 ps' ∧ ps ⊆ ps' ∧ (path ∈ ps' ∨ path = 0#usize) ⦄ := by
  unfold eval.paths.Paths.at
  refine spec_bind (read_path_spec directPaths heap.cells.property (state := ()) trivial E I path key hp) ?_
  rintro ⟨result,out,next⟩ post
  cases result with
  | Err => exact False.elim post
  | Ok => exact (spec_ok _).mpr post.2.2

end Lemma.Link.PathsSpec
