module
public import Proofs.Room.QueryIsolated
public import Specification.Ir.Address

/-! The two walks of an isolated request use the clipped supplied-read table throughout. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Machine

namespace Lemma.Link.RoomQ

open Room

/-- All per-occurrence charges of the second walk, including the first walk's
materialization maxima, are computed with the same request cap. -/
abbrev RequestFields (P : Program) (A : Annotations) (N cells : Nat)
    (folds : plan.room.Folds) : Prop :=
  letI : ReadPolicy P := .request P cells
  Walk2 P A N folds

/-- Charges of the regional walk using the same read cap as the program walk. -/
abbrev RequestRegions (P : Program) (A : Annotations) (N cells : Nat)
    (reg : plan.room.Regions) : Prop :=
  letI : ReadPolicy P := .request P cells
  RegAcc P A N P.definitions.length reg.hpath reg.hren reg.sw reg.ent_max reg.rel reg.given

theorem RequestWalk.fieldsRegions {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {rows : Usize} {sh : plan.Shared}
    {sup : alloc.vec.Vec (alloc.vec.Vec (Usize × U128))} {folds : plan.room.Folds}
    {reg : plan.room.Regions} {rho : alloc.vec.Vec U128} {cells : Nat}
    (hin : BudgetInputs rp ra P A)
    (hsh : plan.Shared.new rp ra { steps := 0#usize, rows } = ok sh)
    (hrows : rows.val < nameLimit)
    (hsup : ∀ d l, (mgetU sup.val d l).val = cl (min (supRd P A rows.val d l) (cells / 8)))
    (walk : RequestWalk rp ra sh rows sup folds reg rho) :
    RequestFields P A rows.val cells folds ∧
      (VRep rho.val P.definitions.length (Room.rho P A rows.val) →
        RequestRegions P A rows.val cells reg) := by
  let policy : ReadPolicy P := .request P cells
  obtain ⟨sh', shared, occ, fr⟩ := isolatedShared hin rows hrows
  rw [hsh] at shared
  cases Result.ok_injective shared
  let frames := alloc.vec.Vec.deref sh.frames
  have hfr : VRep frames.val P.definitions.length (P.framesOf A rows.val) :=
    frames_vrep frames _ _ (by simpa [frames] using fr)
  have byFrame : ∀ p < P.definitions.length, ∃ f, frames.val[p]? = some f ∧
      f.val = cl (P.framesOf A rows.val p) := fun p hp =>
    ⟨frames.val[p]'(by rw [hfr.1]; exact hp), List.getElem?_eq_getElem _, hfr.2 p _⟩
  have hv : (alloc.vec.Vec.len rp.definitions).val = P.definitions.length := by
    simp [hin.1.1.length_eq]
  have hN : rows.val < 2 ^ 64 := by unfold nameLimit at hrows; omega
  let big := UScalar.cast .U128 rows
  have hn : big.val = rows.val := cast_usize_u128 rows
  have hc : big.val = cl rows.val := by rw [hn, cl_of_le (by unfold planCap; omega)]
  have hs : ∀ d l, (mgetU (alloc.vec.Vec.deref sup).val d l).val =
      cl (readSupply P A rows.val d l) := by
    rw [deref_val]
    exact hsup
  have proj : ∀ d dd l, ProjOk P (envG (member P A rows.val) (member P A rows.val)
      (argCnt P A rows.val (member P A rows.val)) d) dd l := fun d dd l =>
    (mc_proj P A rows.val (rows.val + 1) dd l).imp_right fun h => ⟨h, h⟩
  obtain ⟨keys,members,args,first,mem,records,mm,i,second,unused,
    keyCall,memberCall,argCall,firstCall,walk1,maxCall,addCall,secondCall,walk2,regions⟩ := walk
  have keysRep := resultOf (most_keys_spec P rp hin.1) keyCall
  have memRep := (resultOf (member_counts_spec P A rows.val rp ra hin big hn hN
    (alloc.vec.Vec.deref sup) hs) memberCall).1
  have low : TabRep (alloc.vec.Vec.deref members).val (member P A rows.val) := by
    rw [deref_val]; exact memRep
  have argsRep := (resultOf (argument_counts_spec P A rows.val rp ra hin big hc
    (alloc.vec.Vec.deref members) (member P A rows.val) low
    (fun dd l => mc_proj P A rows.val _ dd l) (alloc.vec.Vec.deref sup) hs) argCall).1
  have ha : ∀ d < P.definitions.length, ∀ l, CntRep (tget (alloc.vec.Vec.deref args).val d l)
      (argCnt P A rows.val (member P A rows.val) d l) := by
    rw [deref_val]; exact argsRep
  have fst := resultOf (new_folds_spec P _) firstCall
  have snd := resultOf (new_folds_spec P _) secondCall
  rw [hv] at fst snd
  have empty : WalkRep ra P A rows.val false (fun _ _ => 0) 0 0
      (walkOf rp ra big keys 0#u128 0#u128 members args (alloc.vec.Vec.new _) sup) :=
    ⟨rfl, rfl, keysRep, by simp [cl_zero], by simp [cl_zero],
      fun dd l => by simp [mgetU, trow, rfind, alloc.vec.Vec.new, cl_zero], hs⟩
  obtain ⟨hF,len,memGRep,rowIn⟩ := resultOf (walk_all_spec P A rows.val P.definitions.length
    (fun _ _ => 0) 0 0 _ hin empty (member P A rows.val) (member P A rows.val)
    (argCnt P A rows.val (member P A rows.val)) low low ha hc proj frames
    (P.framesOf A rows.val) byFrame false first FoldsN.zero fst) walk1
  have lookup : ∀ d l, (mgetU mem.val d l).val = cl (memRF P A rows.val d l) := by
    intro d l
    rw [memGRep d l (Or.inl rfl), envG_root, memRF_eq]
  have mx := resultOf (mem_max_spec P mem (alloc.vec.Vec.len rp.definitions) hv len
    (memRF P A rows.val) lookup rowIn) maxCall
  have h1 : (1#u128 : U128).val = cl 1 := lit_cl 1 _ rfl (by unfold planCap; omega)
  have increment := resultOf (sat_add_cl 1#u128 records.rrfa 1 (rrfaE P A rows.val) h1
    (walk1_rrfa P A rows.val _ records hF)) addCall
  have full : WalkRep ra P A rows.val false (memRF P A rows.val) (1 + rrfaE P A rows.val)
      (memMax P A rows.val) (walkOf rp ra big keys i mm members args mem sup) :=
    ⟨rfl, rfl, keysRep, increment, mx, by simpa only [deref_val] using lookup, hs⟩
  refine ⟨walk2_of P A rows.val _ folds (resultOf (walk_all_spec P A rows.val
    P.definitions.length (memRF P A rows.val) (1 + rrfaE P A rows.val)
    (memMax P A rows.val) _ hin full (member P A rows.val) (member P A rows.val)
    (argCnt P A rows.val (member P A rows.val)) low low ha hc proj frames
    (P.framesOf A rows.val) byFrame false second FoldsN.zero snd) walk2).1, ?_⟩
  intro hrho
  exact resultOf (regions_spec P A rows.val ra (memRF P A rows.val) (1 + rrfaE P A rows.val)
    (memMax P A rows.val) (walkOf rp ra big keys i mm members args mem sup)
    ⟨hin,full,low,low,ha,hc,proj⟩ hN frames hfr (alloc.vec.Vec.deref sh.occs)
    (by simpa only [deref_val] using occsRep_zipIdx occ)
    (alloc.vec.Vec.deref rho) (by rwa [deref_val])) regions

theorem RequestWalk.fields {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {rows : Usize} {sh : plan.Shared}
    {sup : alloc.vec.Vec (alloc.vec.Vec (Usize × U128))} {folds : plan.room.Folds}
    {reg : plan.room.Regions} {rho : alloc.vec.Vec U128} {cells : Nat}
    (hin : BudgetInputs rp ra P A)
    (hsh : plan.Shared.new rp ra { steps := 0#usize, rows } = ok sh)
    (hrows : rows.val < nameLimit)
    (hsup : ∀ d l, (mgetU sup.val d l).val = cl (min (supRd P A rows.val d l) (cells / 8)))
    (walk : RequestWalk rp ra sh rows sup folds reg rho) :
    RequestFields P A rows.val cells folds :=
  (walk.fieldsRegions hin hsh hrows hsup).1

open Lemma.Bytes

private theorem exactField {x y : Nat} (h : x = cl y) (bound : x < planCap) : x = y := by
  rw [h] at bound ⊢
  exact min_eq_left ((min_lt_iff.mp bound).resolve_right (lt_irrefl _)).le

theorem RequestRegions.hrenEq {P : Program} {A : Annotations} {N cells : Nat}
    {reg : plan.room.Regions} (regions : RequestRegions P A N cells reg)
    (memo : reg.hren.val * bKeyEntry ≤ AddressWidth.w32.roomLimit) :
    letI : ReadPolicy P := .request P cells
    reg.hren.val = Hren P A N := by
  let policy : ReadPolicy P := .request P cells
  have cap : AddressWidth.w32.roomLimit < planCap := by decide
  exact exactField regions.hren (by unfold bKeyEntry at memo; omega)

theorem RequestRegions.swEq {P : Program} {A : Annotations} {N cells : Nat}
    {reg : plan.room.Regions} (regions : RequestRegions P A N cells reg)
    (classes : reg.sw.val * bClassEdge ≤ AddressWidth.w32.roomLimit) :
    reg.sw.val = Sw P A N := by
  let policy : ReadPolicy P := .request P cells
  have cap : AddressWidth.w32.roomLimit < planCap := by decide
  exact exactField regions.sw (by unfold bClassEdge at classes; omega)

/-- Under admission the machine fields are the exact natural sums. -/
structure RequestCharges (P : Program) (A : Annotations) (N cells : Nat)
    (folds : plan.room.Folds) (reg : plan.room.Regions) : Prop where
  rr : letI : ReadPolicy P := .request P cells
       folds.rr.val = rrSum P A N
  mat : letI : ReadPolicy P := .request P cells
        folds.mat.val = matSum P A N
  cellsRuns : letI : ReadPolicy P := .request P cells
              folds.cells_runs.val =
                ((occs P A N).map fun o => o.runs P A N * o.cells P A N false).sum
  pid : letI : ReadPolicy P := .request P cells
        isolatedPid P A N cells folds =
          Dc P A N + Cm * (rrSum P A N + matSum P A N) + 3 * Rreq P A N (cells / 24)
  weighted : letI : ReadPolicy P := .request P cells
             Cm * (((occs P A N).map fun o => o.runs P A N * o.cells P A N false).sum +
               sized P (P.framesOf A N) * (runsSize P A N * cellsSize P A N)) ≤
               walkHeap P A N folds reg

theorem RequestFields.exactCharges {P : Program} {A : Annotations} {N cells base : Nat}
    {folds : plan.room.Folds} {reg : plan.room.Regions}
    (fields : RequestFields P A N cells folds)
    (pid : isolatedPid P A N cells folds * bRecord ≤ AddressWidth.w32.roomLimit)
    (heap : (base + (walkHeap P A N folds reg + Hsup P cells + Hureq P A N (cells / 24))) *
      bCell ≤ AddressWidth.w32.roomLimit) : RequestCharges P A N cells folds reg := by
  let policy : ReadPolicy P := .request P cells
  have cap : AddressWidth.w32.roomLimit < planCap := by decide
  unfold isolatedPid bRecord Cm at pid
  have hr := exactField fields.rr (by omega)
  have hm := exactField fields.mat (by omega)
  have weighted : Cm * (folds.cells_runs.val +
      sized P (P.framesOf A N) * (runsSize P A N * cellsSize P A N)) ≤
      walkHeap P A N folds reg := by
    dsimp only [walkHeap]
    omega
  have hc := exactField fields.cellsRuns (by unfold Cm at weighted; unfold bCell at heap; omega)
  refine ⟨hr, hm, hc, ?_, ?_⟩
  · unfold isolatedPid
    rw [hr, hm]
  · rwa [hc] at weighted

/-- The saturating operations of a successful walk preserve every heap charge
in their sum, including the shared root and route reserves. -/
theorem RequestFields.walkExact {P : Program} {A : Annotations} {N cells : Nat}
    {folds : plan.room.Folds} {reg : plan.room.Regions}
    (fields : RequestFields P A N cells folds)
    (regions : RequestRegions P A N cells reg)
    (bound : walkHeap P A N folds reg < planCap) :
    letI : ReadPolicy P := .request P cells
    walkHeap P A N folds reg =
      Cm * (((occs P A N).map fun o => o.runs P A N * o.cells P A N false).sum +
        sized P (P.framesOf A N) * (runsSize P A N * cellsSize P A N)) +
      Hpath P A N + Hren P A N * (1 + 3 * Kb P (bmax P A N) (rhoMax P A N)) +
      Hglob P A N := by
  let policy : ReadPolicy P := .request P cells
  refine exactField ?_ bound
  rw [← cl_of_le bound.le]
  simp only [walkHeap, fields.binmax, fields.cellsRuns, regions.hpath, regions.hren,
    regions.rel, regions.given, Hpath, Hren, Hglob, KDx, hglobAt, Kb]
  refine cl_add_congr (cl_add_congr (cl_add_congr ?_ (cl_cl _)) ?_) ?_
  · exact cl_mul_congr rfl (cl_add_congr (cl_cl _) rfl)
  · exact cl_mul_congr (cl_cl _) (cl_add_congr rfl (cl_mul_congr rfl
      (cl_add_congr rfl (cl_mul_congr rfl (cl_mul_congr rfl (cl_cl _))))))
  · exact cl_add_congr (cl_add_congr rfl (cl_cl _))
      (cl_mul_congr (cl_add_congr rfl (cl_cl _)) (cl_cl _))

end Lemma.Link.RoomQ
