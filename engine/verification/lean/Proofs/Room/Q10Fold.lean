module
public import Proofs.Room.Q9Tab

/-! `plan::room` (`query_room`), what `fold` adds for one occurrence: the Lean record of the sums and
maxima (`FoldsN`), how the Rust `Folds` stands for it (`FoldsRep`), the occurrence as the Rust `Site`
gives it (`SiteRep`), the walk (`WalkRep`), the step of the record (`FoldsN.step`), and the loops of
`fold`: the greatest `memRF` over the definitions of a projection and the counts of the arguments of
an application. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- The sums and maxima that `fold` keeps, unsaturated; `cellsRuns` the cells of every run of the
step at a place (`Occ.runs` times `Occ.cells`). -/
structure FoldsN where
  vmax : Nat
  eimax : Nat
  elmax : Nat
  famax : Nat
  lmax : Nat
  partsmax : Nat
  binmax : Nat
  rdmax : Nat
  rrmax : Nat
  cells : Nat
  rr : Nat
  mat : Nat
  places : Nat
  rrfa : Nat
  args : Nat → Nat → Cnt
  cellsRuns : Nat

/-- The rows of a table of arguments have distinct labels, each a name. -/
def ArgsOk (P : Program) (t : List (alloc.vec.Vec (Usize × plan.room.Cnt))) : Prop :=
  ∀ dd, ((trow t dd).map (·.1)).Nodup ∧ ∀ x ∈ (trow t dd).map (·.1), x.val < nameLimit ∧ ArgumentLabel P x.val

/-- The Rust `Folds` stands for the record, saturated at `planCap`, with `n` rows of arguments. -/
structure FoldsRep (P : Program) (out : plan.room.Folds) (n : Nat) (X : FoldsN) : Prop where
  vmax : out.vmax.val = cl X.vmax
  eimax : out.eimax.val = cl X.eimax
  elmax : out.elmax.val = cl X.elmax
  famax : out.famax.val = cl X.famax
  lmax : out.lmax.val = cl X.lmax
  partsmax : out.partsmax.val = cl X.partsmax
  binmax : out.binmax.val = cl X.binmax
  rdmax : out.rdmax.val = cl X.rdmax
  rrmax : out.rrmax.val = cl X.rrmax
  cells : out.cells.val = cl X.cells
  rr : out.rr.val = cl X.rr
  mat : out.mat.val = cl X.mat
  places : out.places.val = cl X.places
  rrfa : out.rrfa.val = cl X.rrfa
  args : TabRep out.args.val X.args
  len : out.args.val.length = n
  ok : ArgsOk P out.args.val
  cellsRuns : out.cells_runs.val = cl X.cellsRuns

/-- The count of the label `l` of `d` raised to `C`. -/
def supAt (f : Nat → Nat → Cnt) (d l : Nat) (C : Cnt) : Nat → Nat → Cnt :=
  fun dd ll => if dd = d ∧ ll = l then Cnt.sup (f d l) C else f dd ll

/-- The counts of labels raised in order. -/
def argsFold (f : Nat → Nat → Cnt) (d : Nat) (L : List (Nat × Cnt)) : Nat → Nat → Cnt :=
  L.foldl (fun g p => supAt g d p.1 p.2) f

/-- `Occ.mat` with the reads and families of the members `M`, `e1` for `1 + rrfaE` and `mm` for
`memMax` (the first walk of `query_room` has none of them yet). -/
noncomputable def matG (P : Program) (A : Annotations) (N : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat)
    (o : Occ) : Nat :=
  match o.e with
  | .project _ l s _ =>
    (o.F * (o.kidC P A N 0).v + o.sa * (o.kidW P A N 0).v) * (1 + s.sup fun dd => M dd l)
  | .binder j => o.absT j * e1
  | .first _ | .last _ | .find _ _ | .lookup _ _ => o.elS P A N * e1
  | .unique _ | .index _ =>
    o.elS P A N * e1 + o.F * ((o.kidW P A N 0).ei * κ P) * (1 + mm)
  | _ => 0

theorem matG_eq (P : Program) (A : Annotations) (N : Nat) (o : Occ) :
    matG P A N (memRF P A N) (1 + rrfaE P A N) (memMax P A N) o = o.mat P A N := by
  unfold matG Occ.mat
  rfl

/-- The arguments of an application with their counts in the abstract environment. -/
noncomputable def argList (P : Program) (A : Annotations) (N : Nat) (o : Occ)
    (args : List (Nat × Expr)) : List (Nat × Cnt) :=
  (args.zip o.a.parts).map fun x => (x.1.1, cnt P A N o.W x.1.2 x.2)

/-- The binders around an application (`Room.bmax`): the positions it adds after the application
to the key of its instance. -/
def appBinders (o : Occ) : Nat :=
  match o.e with
  | .apply _ _ _ => o.W.ops.length
  | _ => 0

/-- What `fold` adds for the occurrence `o`, with `n` rows of arguments. -/
noncomputable def FoldsN.step (P : Program) [policy : ReadPolicy P] (A : Annotations) (N : Nat) (reg : Bool) (n : Nat)
    (M : Nat → Nat → Nat) (e1 mm : Nat) (X : FoldsN) (o : Occ) : FoldsN :=
  let V := cnt P A N o.W o.e o.a
  { vmax := if reg then X.vmax else max X.vmax V.v
    eimax := if reg then X.eimax else max X.eimax V.ei
    elmax := if reg then X.elmax else max X.elmax V.el
    famax := if reg then X.famax else max X.famax V.fa
    lmax := if reg then X.lmax else max X.lmax (len o.a)
    partsmax := if reg then X.partsmax else max X.partsmax o.e.parts.length
    binmax := if reg then X.binmax else max X.binmax (appBinders o)
    rdmax := if reg then X.rdmax else max X.rdmax (o.rdW P A N)
    rrmax := if reg then X.rrmax else max X.rrmax (o.rrOne P A N)
    cells := X.cells + o.cells P A N reg
    rr := if reg then X.rr else X.rr + o.rr P A N
    mat := if reg then X.mat else X.mat + matG P A N M e1 mm o
    places := X.places + o.F
    rrfa := if !reg && o.prod then max X.rrfa (o.rrOne P A N + V.fa) else X.rrfa
    args := match o.e with
      | .apply g _ args => if g < n then argsFold X.args g (argList P A N o args) else X.args
      | _ => X.args
    cellsRuns := X.cellsRuns + o.runs P A N * o.cells P A N reg }

/-- The occurrence `o` as the Rust `Site` gives it. -/
structure SiteRep (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (N : Nat) (id : Nat) (s : plan.room.Site) (o : Occ) : Prop where
  node : rp.exprs.nodes.val[id]? = some s.node
  expr : ExprRep rp.exprs.nodes.val id o.e
  has : P.HasExpr o.e
  ann : AnnRefRep ra s.a o.a
  f : s.f.val = cl o.F
  sa : s.sa.val = cl o.sa
  abs : AbsRep s.abs.val o.abs
  ops : OpsRep s.ops.val o.W.ops
  kw : QKids s.kw.val o.e (kidCnt P A N false o.W o.e o.a)
  kc : QKids s.kc.val o.e (kidCnt P A N true o.C o.e o.a)
  kwcl : ∀ c ∈ s.kw.val, ∃ K, CntRep c K
  vw : CntRep s.vw (cnt P A N o.W o.e o.a)
  vc : CntRep s.vc (cntB P A N true o.C o.e o.a)
  count : ∀ g nl args, o.e = .apply g nl args →
    s.count.val = min o.e.parts.length o.a.parts.length ∧
    ∀ i < s.count.val, ∃ h : i < s.kw.val.length,
      CntRep s.kw.val[i] (kidCnt P A N false o.W o.e o.a i)
  prod : s.prod = o.prod

/-- The walk: with `reg`, the most keys, `M`, `e1`, `mm` for what `matG` reads, and `Room.supRd`
by definition and label. -/
structure WalkRep (ra : ir.annotations.Annotations) (P : Program) [policy : ReadPolicy P] (A : Annotations) (N : Nat)
    (reg : Bool) (M : Nat → Nat → Nat) (e1 mm : Nat) (w : plan.room.Walk) : Prop where
  ann : w.annotations = ra
  reg : w.reg = reg
  keys : w.keys.val = cl (κ P)
  e1 : w.e1.val = cl e1
  mm : w.mem_max.val = cl mm
  mem : ∀ dd l, (mgetU w.mem.val dd l).val = cl (M dd l)
  sup : ∀ dd l, (mgetU w.sup.val dd l).val = cl (readSupply P A N dd l)

/-! ## The loops of `fold` -/

/-- The greatest `M dd l` over the definitions `ds` of a projection. -/
theorem fold_loop1_spec (mem : Slice (alloc.vec.Vec (Usize × U128))) (M : Nat → Nat → Nat)
    (hm : ∀ dd l, (mgetU mem.val dd l).val = cl (M dd l)) (l : Usize) (ds : alloc.vec.Vec Usize) :
    plan.room.fold_loop1 mem l ds 0#u128 0#usize ⦃ r =>
      r.val = cl ((ds.val.map fun d => M d.val l.val).foldr max 0) ⦄ := by
  unfold plan.room.fold_loop1 plan.room.fold_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => ds.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ds.val.length ∧
      q.1.val = cl (((ds.val.take q.2.val).map fun d => M d.val l.val).foldr max 0))
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    dsimp only at hi hb ⊢
    by_cases hil : i < alloc.vec.Vec.len ds
    · have hil' : i.val < ds.val.length := (vec_len_lt ds i).mp hil
      simp only [hil, ↓reduceIte]
      have hx : ds.val[i.val]? = some ds.val[i.val] := List.getElem?_eq_getElem hil'
      step as ⟨di, hdi⟩
      step with mem_of_spec mem di l as ⟨m, hmv⟩
      step with max_cl b m _ _ hb (by rw [hmv]; exact hm di.val l.val) as ⟨b1, hb1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hb1, hi1, List.take_add_one, List.getElem?_eq_getElem hil', List.map_append]
      have hdi' : ds.val[i.val] = di := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice, hx] using hdi.symm
      simp only [Option.toList_some, List.map_cons, List.map_nil, foldr_max_concat, hdi']
    · have hil' : ¬ i.val < ds.val.length := fun h => hil ((vec_len_lt ds i).mpr h)
      simp only [hil, ↓reduceIte, spec_ok]
      have : i.val = ds.val.length := by omega
      rw [this, List.take_length] at hb
      exact hb
  · exact ⟨by simp, by simp [cl_zero]⟩

/-- Each row contains distinct names from the program's application arguments. -/
theorem argument_row_room {P : Program} (hw : Platform64 ∨ NarrowWalk P)
    (xs : List Usize) (hn : xs.Nodup)
    (hb : ∀ x ∈ xs, x.val < nameLimit ∧ ArgumentLabel P x.val) : xs.length < Usize.max := by
  have hinj : (xs.map (·.val)).Nodup := by
    refine List.Nodup.map_on ?_ hn
    intro a _ b _ h
    scalar_tac
  obtain ⟨labels, hcard, hsub⟩ : ∃ labels : Finset Nat, labels.card < Usize.max ∧
      ∀ x ∈ xs, x.val ∈ labels := by
    rcases hw with hw | hn
    · refine ⟨Finset.range nameLimit, ?_, fun x hx => Finset.mem_range.mpr (hb x hx).1⟩
      rw [Finset.card_range, pl2_usize_max_64 hw]
      norm_num [nameLimit]
    · obtain ⟨labels, hcard, hsub⟩ := hn.labels
      refine ⟨labels, ?_, fun x hx => hsub _ (hb x hx).2⟩
      unfold largest at hcard
      have : 4294967295 ≤ Usize.max := by scalar_tac
      omega
  have h : (xs.map (·.val)).toFinset ⊆ labels := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact hsub x hx
  have := Finset.card_le_card h
  rw [List.toFinset_card_of_nodup hinj, List.length_map] at this
  omega

/-- The labels of the arguments, with `K` the counts of their parts. -/
def argsAt (args : List ir.program.Argument) (K : Nat → Cnt) (m : Nat) : List (Nat × Cnt) :=
  (List.range m).map fun i => ((args[i]?.map (·.label.val)).getD 0, K i)

theorem argsAt_succ (args : List ir.program.Argument) (K : Nat → Cnt) (m : Nat) :
    argsAt args K (m + 1) = argsAt args K m ++ [((args[m]?.map (·.label.val)).getD 0, K m)] := by
  simp [argsAt, List.range_succ]

/-- One step of the loops over the arguments: `sup_into` at the label of the argument `i`. -/
theorem args_step {P : Program} (s : Slice plan.room.Cnt) (v : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt)))
    (g : Usize) (args : alloc.vec.Vec ir.program.Argument) (i : Usize) (n : Nat) (f : Nat → Nat → Cnt)
    (K : Nat → Cnt) (hv : TabRep v.val (argsFold f g.val (argsAt args.val K i.val)))
    (hlen : v.val.length = n) (hg : g.val < n) (hok : ArgsOk P v.val)
    (hlab : ∀ a ∈ args.val, a.label.val < nameLimit ∧ ArgumentLabel P a.label.val) (hi : i.val < args.val.length)
    (hp : Platform64 ∨ NarrowWalk P) (hk : ∃ h : i.val < s.val.length, CntRep s.val[i.val] (K i.val)) :
    (do
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
      let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Argument) args i
      let c ← Slice.index_usize s i
      let s2 ← plan.room.sup_into s1 g a.label c
      let i3 ← i + 1#usize
      let v1 := deref_mut_back s2
      ok (cont (v1, i3)) : Result (ControlFlow ((alloc.vec.Vec (alloc.vec.Vec (Usize ×
        plan.room.Cnt))) × Usize) (alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt))))) ⦃ r =>
      ∃ v1 i3, r = cont (v1, i3) ∧ i3.val = i.val + 1 ∧
        TabRep v1.val (argsFold f g.val (argsAt args.val K i3.val)) ∧ v1.val.length = n ∧
        ArgsOk P v1.val ⦄ := by
  obtain ⟨hks, hkr⟩ := hk
  have hx : args.val[i.val]? = some args.val[i.val] := List.getElem?_eq_getElem hi
  have hai : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Argument) args i =
      ok args.val[i.val] := by
    rw [alloc.vec.Vec.index_slice_index]
    obtain ⟨x, hx1, hxe⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.index_usize_spec args i hi)
    rw [hx1, hxe]
  have hci : Slice.index_usize s i = ok s.val[i.val] := slice_at i (List.getElem?_eq_getElem hks)
  have hderef : lift (alloc.vec.Vec.deref_mut v) =
      ok (v.slice, fun s => ({ slice := s } : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt)))) :=
    rfl
  rw [hderef]
  simp only [bind_ok, hai, hci]
  have hrow : (trow v.val g.val).length < Usize.max := by
    obtain ⟨hnd, hb⟩ := hok g.val
    simpa using argument_row_room hp _ hnd hb
  step with sup_into_spec v.slice g args.val[i.val].label s.val[i.val] _ (K i.val) hv hkr
    (by show g.val < v.val.length; omega) hrow as ⟨t, ht1, ht2, ht3, ht4, ht5, ht6⟩
  step as ⟨i3, hi3⟩
  refine ⟨_, i3, rfl, hi3, ?_, ?_, ?_⟩
  · show TabRep t.val _
    rw [hi3, argsAt_succ, argsFold, List.foldl_append, ← argsFold]
    simp only [hx, Option.map_some, Option.getD_some]
    exact ht1
  · show t.val.length = n
    rw [ht2]; exact hlen
  · intro dd
    show ((trow t.val dd).map (·.1)).Nodup ∧ ∀ x ∈ (trow t.val dd).map (·.1), x.val < nameLimit ∧ ArgumentLabel P x.val
    by_cases hdd : dd = g.val
    · subst hdd
      obtain ⟨hnd, hb⟩ := hok g.val
      refine ⟨ht6 hnd, fun x hx' => ?_⟩
      rcases ht5 x hx' with h | h
      · rw [h]; exact hlab _ (List.getElem_mem hi)
      · exact hb x h
    · rw [ht3 dd hdd]
      exact hok dd

/-- The loop loop0 of `fold`: `sup_into` at the label of each argument with a count. -/
theorem fold_loop0_spec {P : Program} (s : Slice plan.room.Cnt) (cnt : Usize)
    (v : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt))) (g : Usize)
    (args : alloc.vec.Vec ir.program.Argument) (n : Nat) (f : Nat → Nat → Cnt) (K : Nat → Cnt)
    (hv : TabRep v.val f) (hlen : v.val.length = n) (hg : g.val < n) (hok : ArgsOk P v.val)
    (hlab : ∀ a ∈ args.val, a.label.val < nameLimit ∧ ArgumentLabel P a.label.val) (hp : Platform64 ∨ NarrowWalk P)
    (hK : ∀ j < min args.val.length cnt.val, ∃ h : j < s.val.length, CntRep s.val[j] (K j)) :
    plan.room.fold_loop0 s cnt v g args 0#usize ⦃ r =>
      TabRep r.val (argsFold f g.val (argsAt args.val K (min args.val.length cnt.val))) ∧
      r.val.length = n ∧ ArgsOk P r.val ⦄ := by
  unfold plan.room.fold_loop0 plan.room.fold_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt)) × Usize) =>
      args.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ min args.val.length cnt.val ∧
      TabRep q.1.val (argsFold f g.val (argsAt args.val K q.2.val)) ∧ q.1.val.length = n ∧
      ArgsOk P q.1.val)
  · rintro ⟨u, i⟩ ⟨hi, hu, hul, huo⟩
    dsimp only at hi hu hul huo ⊢
    by_cases ha : i < alloc.vec.Vec.len args
    · have ha' : i.val < args.val.length := (vec_len_lt args i).mp ha
      simp only [ha, ↓reduceIte]
      by_cases hc : i < cnt
      · have hc' : i.val < cnt.val := by scalar_tac
        simp only [hc, ↓reduceIte]
        refine spec_mono (args_step s u g args i n f K hu hul hg huo hlab ha' hp
          (hK i.val (by omega))) ?_
        rintro r ⟨v1, i3, rfl, hi3, h1, h2, h3⟩
        dsimp only
        exact ⟨⟨by omega, h1, h2, h3⟩, by omega⟩
      · have hc' : ¬ i.val < cnt.val := by scalar_tac
        simp only [hc, ↓reduceIte, spec_ok]
        have : i.val = min args.val.length cnt.val := by omega
        rw [← this]
        exact ⟨hu, hul, huo⟩
    · have ha' : ¬ i.val < args.val.length := fun h => ha ((vec_len_lt args i).mpr h)
      simp only [ha, ↓reduceIte, spec_ok]
      have : i.val = min args.val.length cnt.val := by omega
      rw [← this]
      exact ⟨hu, hul, huo⟩
  · exact ⟨by simp, by simpa [argsAt, argsFold] using hv, hlen, hok⟩

/-- The loop loop2 of `fold`: `sup_into` at the label of each argument with a count. -/
theorem fold_loop2_spec {P : Program} (s : Slice plan.room.Cnt) (cnt : Usize)
    (v : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt))) (g : Usize)
    (args : alloc.vec.Vec ir.program.Argument) (n : Nat) (f : Nat → Nat → Cnt) (K : Nat → Cnt)
    (hv : TabRep v.val f) (hlen : v.val.length = n) (hg : g.val < n) (hok : ArgsOk P v.val)
    (hlab : ∀ a ∈ args.val, a.label.val < nameLimit ∧ ArgumentLabel P a.label.val) (hp : Platform64 ∨ NarrowWalk P)
    (hK : ∀ j < min args.val.length cnt.val, ∃ h : j < s.val.length, CntRep s.val[j] (K j)) :
    plan.room.fold_loop2 s cnt v g args 0#usize ⦃ r =>
      TabRep r.val (argsFold f g.val (argsAt args.val K (min args.val.length cnt.val))) ∧
      r.val.length = n ∧ ArgsOk P r.val ⦄ := by
  unfold plan.room.fold_loop2 plan.room.fold_loop2.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt)) × Usize) =>
      args.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ min args.val.length cnt.val ∧
      TabRep q.1.val (argsFold f g.val (argsAt args.val K q.2.val)) ∧ q.1.val.length = n ∧
      ArgsOk P q.1.val)
  · rintro ⟨u, i⟩ ⟨hi, hu, hul, huo⟩
    dsimp only at hi hu hul huo ⊢
    by_cases ha : i < alloc.vec.Vec.len args
    · have ha' : i.val < args.val.length := (vec_len_lt args i).mp ha
      simp only [ha, ↓reduceIte]
      by_cases hc : i < cnt
      · have hc' : i.val < cnt.val := by scalar_tac
        simp only [hc, ↓reduceIte]
        refine spec_mono (args_step s u g args i n f K hu hul hg huo hlab ha' hp
          (hK i.val (by omega))) ?_
        rintro r ⟨v1, i3, rfl, hi3, h1, h2, h3⟩
        dsimp only
        exact ⟨⟨by omega, h1, h2, h3⟩, by omega⟩
      · have hc' : ¬ i.val < cnt.val := by scalar_tac
        simp only [hc, ↓reduceIte, spec_ok]
        have : i.val = min args.val.length cnt.val := by omega
        rw [← this]
        exact ⟨hu, hul, huo⟩
    · have ha' : ¬ i.val < args.val.length := fun h => ha ((vec_len_lt args i).mpr h)
      simp only [ha, ↓reduceIte, spec_ok]
      have : i.val = min args.val.length cnt.val := by omega
      rw [← this]
      exact ⟨hu, hul, huo⟩
  · exact ⟨by simp, by simpa [argsAt, argsFold] using hv, hlen, hok⟩

/-! ## Parts of `rrOne` and `rr` -/

/-- The reads of a record outside `rdW` and the bodies. -/
noncomputable def extraOne (P : Program) (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  match o.e with
  | .binder j => (o.W.ops.getD j Cnt.zero).el
  | .first _ | .last _ | .find _ _ | .lookup _ _ => (o.kidW P A N 0).el
  | .unique _ | .index _ => (o.kidW P A N 0).el + (o.kidW P A N 0).ei * κ P
  | _ => 0

theorem rrOne_eq (P : Program) [policy : ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) :
    o.rrOne P A N = o.rdW P A N + extraOne P A N o + (if o.e.bodyOp?.isSome then 2 else 0) := rfl

/-- The reads of the records outside `rdC`, `rdW` and the bodies. -/
noncomputable def extraRR (P : Program) (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  match o.e with
  | .binder j => o.absT j
  | .first _ | .last _ | .find _ _ | .lookup _ _ => o.elS P A N
  | .unique _ | .index _ => o.elS P A N + o.F * ((o.kidW P A N 0).ei * κ P)
  | _ => 0

theorem rr_eq (P : Program) [policy : ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) :
    o.rr P A N = o.rdC P A N false + o.sa * o.rdW P A N + extraRR P A N o +
      (if o.e.bodyOp?.isSome then 2 * o.F else 0) := rfl

/-! ## The arguments of an application -/

theorem argsRep_label {nodes : List ir.program.Node} :
    ∀ {args : List ir.program.Argument} {ars : List (Nat × Expr)}, ArgsRep nodes args ars →
      args.length = ars.length ∧ ∀ i (h1 : i < args.length) (h2 : i < ars.length),
        args[i].label.val = ars[i].1
  | _, _, .nil => ⟨rfl, fun _ h _ => absurd h (by simp)⟩
  | _, _, .cons hl _ hr => by
    obtain ⟨h1, h2⟩ := argsRep_label hr
    refine ⟨by simp [h1], fun i hi1 hi2 => ?_⟩
    cases i with
    | zero => exact hl.1
    | succ i => exact h2 i (by simpa using hi1) (by simpa using hi2)

theorem argsRep_names {nodes : List ir.program.Node} :
    ∀ {args : List ir.program.Argument} {ars : List (Nat × Expr)}, ArgsRep nodes args ars →
      ∀ a ∈ args, a.label.val < nameLimit
  | _, _, .nil => fun _ h => absurd h (by simp)
  | _, _, .cons hl _ hr => by
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · subst h; exact hl.1 ▸ hl.2
    · exact argsRep_names hr x h

theorem argsRep_labels {nodes : List ir.program.Node} {P : Program} {d n : Nat}
    {args : List ir.program.Argument} {ars : List (Nat × Expr)}
    (hh : P.HasExpr (.apply d n ars)) (ha : ArgsRep nodes args ars) :
    ∀ a ∈ args, a.label.val < nameLimit ∧ ArgumentLabel P a.label.val := by
  intro a h
  refine ⟨argsRep_names ha a h, d, n, ars, hh, ?_⟩
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h
  obtain ⟨hl, hm⟩ := argsRep_label ha
  have hi' : i < ars.length := by omega
  refine ⟨ars[i].2, ?_⟩
  rw [← hget, hm i hi hi']
  exact List.getElem_mem hi'

/-- The labels and counts that the loop over the arguments raises are those of `argList`. -/
theorem argsAt_eq {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) (P : Program) (A : Annotations) (N : Nat)
    (o : Occ) (g nl : Nat) (he : o.e = .apply g nl ars) :
    argsAt args (kidCnt P A N false o.W o.e o.a) (min ars.length o.a.parts.length) =
      argList P A N o ars := by
  obtain ⟨hl, hlab⟩ := argsRep_label h
  apply List.ext_getElem
  · simp [argsAt, argList]
  · intro i h1 h2
    have hi1 : i < ars.length := by simp [argsAt] at h1; omega
    have hi2 : i < o.a.parts.length := by simp [argsAt] at h1; omega
    simp only [argsAt, argList, List.getElem_map, List.getElem_range, List.getElem_zip]
    rw [List.getElem?_eq_getElem (by omega : i < args.length)]
    simp only [Option.map_some, Option.getD_some]
    rw [hlab i (by omega) hi1]
    congr 1
    simp only [kidCnt, he, Expr.parts, List.getElem?_map, List.getElem?_eq_getElem hi1,
      Option.map_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    rfl

end Lemma.Link.RoomQ
