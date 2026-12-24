module
public import Proofs.Bounds.AnswerWork
public import Proofs.Steps.StepKeyedLoop

/-! Raw read multiplicity. A path can read a list and then force a row,
each charged to a separate segment. A keyed scan can read the entire key
of every instance, even when all those reads are of the same places. -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Ir Lemma.Ir.BoundProof Lemma.Link
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

variable {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
  {n : Nat} {os : List Outcome} {ts : List Thunk} {Φ : Frame}

private theorem instance_reads {k : Key} {i : Instance} (h : InstanceAt c M k i rs) :
    rs.length ≤ k.length := by
  induction h with
  | root => simp
  | app _ _ _ _ hq ih => simp [hq,ih]
  | row _ _ _ _ _ hf _ hq ih =>
    have := hf.length_le
    simp only [hq, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem path_reads {k : Key} (h : PathRead c M k o rs) : rs.length ≤ k.length := by
  cases h with
  | inst hi _ => exact instance_reads hi
  | missing hi _ _ _ _ _ _ hq _ =>
    have := instance_reads hi
    simp only [hq, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem paths_reads {ks : List Key} (h : PathsReadW c M o ks os rs) :
    rs.length ≤ (ks.map List.length).sum := by
  induction h with
  | nil => simp
  | read _ h _ ih =>
    rw [List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (path_reads h) ih
  | wrong _ _ ih => exact ih.trans (Nat.le_add_left _ _)

private theorem factor_reads (fs : List (Key × Nat × Nat × Int)) :
    ((fs.map (·.1)).map List.length).sum + fs.length ≤
      (fs.map fun f => 8 * (f.1.length + 3)).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Reading a supplied value needs at most one read per unit path
segment and one per unit size, all covered by its existing cell count. -/
theorem supply_reads {i : Instance} {l : Nat} {Tm T : Ty} {v : ReqVal}
    (h : ReadsSup c M Φ i l Tm T v rs o) : rs.length ≤ v.cost := by
  induction h using ReadsSup.rec
    (motive_2 := fun _ xs r _ _ => r.length ≤ ReqVal.costs xs) with
  | wrong | bool | num | text | ratio | rowsInst | rowsRow | nil => exact Nat.zero_le _
  | @amount meas x fs os osS rj o hs hj h ho =>
    have size := sizePlaces_length_le (fs.map fun f => (f.2.1, f.2.2.1)) os
    rw [List.length_map] at size
    rw [List.length_append, ReqVal.cost]
    exact (Nat.add_le_add (paths_reads hj) size).trans ((factor_reads fs).trans (Nat.le_add_left _ _))
  | range _ _ _ _ ha hb =>
    rw [List.length_append,ReqVal.cost]
    omega
  | list _ _ _ ih =>
    rw [ReqVal.cost]
    exact ih.trans (Nat.le_add_left _ _)
  | cons _ _ ha hb =>
    rw [List.length_append, ReqVal.costs]
    exact Nat.add_le_add ha hb

private theorem junction_reads {b : Bool} {ps : List Place} (h : GetJunction M b ps rs os) :
    rs.length ≤ ps.length := by
  induction h <;> simp only [List.length_nil, List.length_cons] <;> omega

private theorem choose_reads {d : Expr} {bs : List (Expr × Expr)}
    (h : Chooses M Φ bs d rs o) : rs.length ≤ bs.length + 1 := by
  induction h <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem find_reads {op cond : Expr} {k : Nat}
    (h : Finds c M op Φ cond k ts rs o) : rs.length ≤ ts.length + 1 := by
  induction h with
  | isTrue _ hf =>
    have := hf.length_le
    simp only [List.length_cons]
    omega
  | nil | isFalse | other => simp only [List.length_cons,List.length_nil]; omega

theorem list_width {v : Value} (width : ListWidth M n) (hl : M π = some (.val v))
    (hv : v.asList? = some ts) : ts.length ≤ n := by
  simpa only [listLen_val,hv,Option.map_some,Option.getD_some] using width _ _ hl

/-- Constructing rows allocates instances but reads no dependencies,
regardless of how many captured arguments the owner supplies. -/
def suppliedReads : ReqVal → Nat
  | .rows _ => 0
  | v => v.cost

private theorem reads_limit {i : Instance} {l : Nat} {Tm T : Ty} {v : ReqVal}
    (h : ReadsSup c M Φ i l Tm T v rs o) : rs.length ≤ suppliedReads v := by
  cases v with
  | rows => cases h <;> exact Nat.zero_le _
  | _ => exact supply_reads h

/-- A step reads syntax operands, request paths, or a list and its elements.
A lookup scans its table without creating one read per candidate. -/
noncomputable def readLimit (c : Ctx) (n : Nat) : Nat :=
  max (max (2 * c.prog.mostParts) (c.mostOfValues suppliedReads)) (2 + n * (1 + c.prog.mostKeys))

theorem step_reads (intake : c.Intake) (parts : π.expr.parts.length ≤ c.prog.mostParts)
    (width : ListWidth M n) (step : Step c M π rs o) : rs.length ≤ readLimit c n := by
  have large : n ≤ n * (1 + c.prog.mostKeys) := Nat.le_mul_of_pos_right _ (by omega)
  unfold readLimit
  cases step with
  | binder _ h | givenBound _ h =>
    have := h.length_le
    omega
  | givenSupplied _ _ _ hr h =>
    exact le_max_of_le_left (le_max_of_le_right
      ((reads_limit h).trans (Ctx.le_values intake.finite suppliedReads hr)))
  | @unit Φ fs os osS o h hs ho =>
    have size := sizePlaces_length_le (fs.map fun f => (f.2.1, f.2.2.1)) os
    simp only [Expr.parts, List.length_append, List.length_map] at parts size ⊢
    omega
  | prim | violate | lookup =>
    simp only [Expr.parts, List.length_cons, List.length_map] at parts ⊢
    omega
  | and h _ | or h _ =>
    have len := junction_reads h
    simp only [Expr.parts, List.length_map] at parts len
    omega
  | choose h =>
    have len := choose_reads h
    simp only [Expr.parts,List.length_cons,List.length_flatMap,List.length_nil,
      List.map_const', List.sum_replicate_nat] at parts
    rw [List.length_reverse] at len
    omega
  | filter hl hv _ _ | sort hl hv _ _ | sum hl hv _ _ | product hl hv _ _ =>
    have := list_width width hl hv
    simp only [List.length_cons,elementPlaces,List.length_mapIdx]
    omega
  | find hl hv h =>
    have := list_width width hl hv
    have := find_reads h
    rw [List.length_cons]
    omega
  | any hl hv h _ | all hl hv h _ =>
    have := list_width width hl hv
    have len := junction_reads h
    simp only [elementPlaces,List.length_mapIdx] at len
    rw [List.length_cons]
    omega
  | first _ _ h | last _ _ _ h =>
    have := h.length_le
    rw [List.length_cons]
    omega
  | unique hl hv h _ | index hl hv h _ =>
    have len := (Lists.keys_scan_lengths (width := c.prog.mostKeys)
      (fun hd => le_mostOf (·.key.length) (List.mem_of_getElem? hd)) h).1
    have := len.trans (Nat.mul_le_mul_right _ (list_width width hl hv))
    rw [List.length_cons]
    omega
  | _ => simp only [List.length_cons,List.length_nil]; omega

/-- All raw read lengths, before deduplication, follow from just the
maximum list length of the memo. -/
theorem Widths.of_lists {A : Annotations} {es : List Entry}
    (setup : Setup c A) (law : TotalLaw c es)
    (rows : ∀ e ∈ es, e.outcome.listLen ≤ n) : Widths es n (readLimit c n) := by
  refine ⟨rows, fun e he => ?_⟩
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨_,_,_,occ⟩ := Works.good_occR (RKA.answer_good_w0 setup law (stepHyp setup) e he)
  refine step_reads setup.intake (Program.parts_le (Works.occR_hasExpr occ)) ?_ (law.1.2 i e hi)
  intro π o got
  obtain ⟨_,a,ha,_,rfl⟩ := RKA.entry_of_memo (ofEntries_take_some got)
  exact rows a (List.mem_of_getElem? ha)

end Lemma.Machine
