module
public import Proofs.Query.RoomLedgerEntryMat
public import Proofs.Query.RoomCountCntMustSplitBinders
public import Proofs.Query.RoomLedgerWalkRaw

/-! Accounting for original sources across the finished tables of either entry. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW
  Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Link.RoomCount
  Lemma.Link.RoomCount.CntS Lemma.Link.QueryWorld Lemma.Link.RoomLedger

variable {kind : RunKind} {w : World} {A : Annotations} {L : Limits}
  {ch : Key → Key} {π₀ : Place} {rec : Place → ARec → Prop}

/-- At a canonical source each family step ensures its destination, even when
the record selecting the family was materialized at a different table. -/
theorem ens_famStep {τ ρ : Place} (ens : Ens kind w ch π₀ τ) (hc : Canon w ch 0 τ τ)
    (step : FamStep w τ ρ) : Ens kind w ch π₀ ρ := by
  cases step with
  | pass read _ => exact ens_of_read ens hc read
  | far far => exact ens_of_elemSrc ens hc (elemFar_src far)
  | fallback => exact ens_of_elemSrc ens hc .fallback

/-- A supplied walk cannot pass a family through to another source. -/
theorem supWalk_no_famStep (E : Demand.Env w A L) {τ ρ : Place} (walk : SupWalk w τ) :
    ¬ FamStep w τ ρ := by
  rcases supWalk_cases E walk with leaf | ⟨Φ, m, u, rfl⟩
  · intro step
    cases step with
    | pass read _ => exact leaf_noRead leaf (Record.mayReadOwn_mayRead read)
    | far far =>
      rcases leaf with ⟨f,n,args,eq⟩ | ⟨l,fb,D,m,dd,eq,-⟩ <;> cases far with
      | picked hx _ => dsimp only at eq; rw [eq] at hx; cases hx
      | _ => cases eq
    | fallback _ missing => exact fallback_not_leaf missing leaf
  · exact famStep_none (Φ := Φ) (e := .sizeOf m u) (fun _ h => h) rfl
      (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) _

/-- Follow a selected family as long as its path remains canonical. The first
noncanonical source is ensured, and its own occurrence pays for the suffix. -/
theorem family_source (E : Demand.Env w A L) {τ σ : Place}
    (path : Relation.ReflTransGen (FamStep w) τ σ) (ens : Ens kind w ch π₀ τ)
    (nc : ¬ Canon w ch 0 σ σ) (ns : ¬ SupWalk w σ) :
    ∃ ρ, Ens kind w ch π₀ ρ ∧ ¬ Canon w ch 0 ρ ρ ∧ ¬ SupWalk w ρ ∧
      Relation.ReflTransGen (FamStep w) ρ σ := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_, ens, nc, ns, .refl⟩
  | @head a b step tail ih =>
    by_cases hc : Canon w ch 0 a a
    · exact ih (ens_famStep ens hc step)
    · exact ⟨_, ens, hc, fun h => supWalk_no_famStep E h step, .head step tail⟩

/-- A noncanonical, unsupplied ID comes from the original place where the run
ensured a record, or directly from a canonicalization target. No common finished
table for the selected records is required. -/
theorem joint_source (E : Demand.Env w A L)
    (exactRec : ∀ τ a, rec τ a → ARec.Rep w τ a)
    (families : ∀ τ a, Ens kind w ch π₀ τ → rec τ a → ReachRec w τ a) {σ : Place}
    (h : σ ∈ KMat kind w ch π₀ rec ∪ KRead kind w ch π₀ rec) :
    ∃ τ, (Ens kind w ch π₀ τ ∨ ∃ ρ, Ens kind w ch π₀ ρ ∧ Canon w ch 0 ρ τ) ∧
      ¬ Canon w ch 0 τ τ ∧ ¬ SupWalk w τ ∧ σ ∈ sourceOutputs w τ := by
  obtain ⟨ids, nc, ns⟩ : Ids kind w ch π₀ rec σ ∧ ¬ Canon w ch 0 σ σ ∧
      ¬ SupOrigin kind w ch π₀ rec σ :=
    h.elim (fun p => ⟨p.1, p.2.1, p.2.2.1⟩) (fun p => ⟨p.1, p.2.1, p.2.2.1⟩)
  have noWalk : ¬ SupWalk w σ := fun walk => ns (.inl walk)
  rcases ids with ens | target | ⟨τ,a,ens,ha,mem⟩
  · exact ⟨σ, .inl ens, nc, noWalk, .inr .refl⟩
  · exact ⟨σ, .inr target, nc, noWalk, .inr .refl⟩
  rcases List.mem_append.mp mem with read | fam
  · have own := (exactRec τ a ha).readsOwn σ read
    by_cases hc : Canon w ch 0 τ τ
    · exact ⟨σ, .inl (ens_of_read ens hc own), nc, noWalk, .inr .refl⟩
    · exact ⟨τ, .inl ens, hc, fun walk => ns (.inr ⟨τ,a,ens,walk,ha,mem⟩), .inl own⟩
  · obtain ⟨ρ, he, hn, hw, path⟩ := family_source E (families τ a ens ha σ fam) ens nc noWalk
    exact ⟨ρ, .inl he, hn, hw, .inr path⟩

/-- The canonical place and the planner occurrence that produced a source.
The original frame identifies the definition, enclosing operators and owner. -/
def SourceAt (w : World) (A : Annotations) (origins : Set Place) (o : Occ) (Φ : Frame) : Prop :=
  (⟨Φ,o.e⟩ : Place) ∈ origins ∧ Φ.instance.definition = o.d ∧
    ∃ Γ ns os, OccR w.ctx.prog A o.d Γ ns os Φ.operators Φ.owner o.e o.a

/-- A source assigned to an occurrence. Unit reads use the unit's own read
budget. Member and element sources use the original member or producer site. -/
inductive OccSource (w : World) [ReadPolicy w.ctx.prog] (A : Annotations) (N : Nat) (origins : Set Place) (o : Occ) :
    Place → Nat → Prop where
  | unit {Φ Ψ fs m u} (fromEntry : SourceAt w A origins o Φ) (form : o.e = .unit fs)
      (read : MayReadOwn w ⟨Φ, o.e⟩ ⟨Ψ, .sizeOf m u⟩) :
      OccSource w A N origins o ⟨Ψ, .sizeOf m u⟩ 2
  | member {Φ : Frame} {j : Instance} {l : Nat} {D : Definition} {m : MemberDecl}
      (fromEntry : SourceAt w A origins o Φ)
      (defn : w.ctx.prog.definitions[j.definition]? = some D)
      (member : D.member l = some m)
      (origin : MayReadOwn w ⟨Φ, o.e⟩ ⟨j.frame l, m.expr⟩ ∨
        ElemSrc w ⟨Φ, o.e⟩ ⟨j.frame l, m.expr⟩) :
      OccSource w A N origins o ⟨j.frame l, m.expr⟩ (1 + memRF w.ctx.prog A N j.definition l)
  | element {Φ Ψ p os} (fromEntry : SourceAt w A origins o Φ)
      (producer : p ∈ occs w.ctx.prog A N) (prod : p.prod = true)
      (origin : MayReadOwn w ⟨Φ, o.e⟩ ⟨Ψ, p.e⟩ ∨ ElemSrc w ⟨Φ, o.e⟩ ⟨Ψ, p.e⟩)
      (site : Site w A Ψ os p.e p.a) (env : EnvOK w A p.W Ψ os p.a True) :
      OccSource w A N origins o ⟨Ψ, p.e⟩ (1 + rrfaE w.ctx.prog A N)

/-- Direct sources paid from a canonical unit or projection at its original
occurrence. A finished size read belongs to the unit that read it. -/
inductive DirectSource (w : World) : Place → Place → Prop where
  | size {Φ Ψ fs m u} (read : MayReadOwn w ⟨Φ, .unit fs⟩ ⟨Ψ, .sizeOf m u⟩)
      (far : Ψ.instance.path ≠ Φ.instance.path) :
      DirectSource w ⟨Φ, .unit fs⟩ ⟨Ψ, .sizeOf m u⟩
  | member {Φ x l ds ty} {j : Instance} {D : Definition} {m : MemberDecl}
      (inst : MayOut w ⟨Φ,x⟩ (.val (.inst j))) (defn : w.ctx.prog.definitions[j.definition]? = some D)
      (member : D.member l = some m) : DirectSource w ⟨Φ, .project x l ds ty⟩ ⟨j.frame l, m.expr⟩

noncomputable def directWeight (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) (b : Bool) : Nat :=
  let env := if b then o.C else o.W
  match o.e with
  | .unit _ => 2 * rd0 P A N b env o.e o.a
  | .project _ l ds _ => (kidCnt P A N b env o.e o.a 0).v * (1 + ds.sup fun d => memRF P A N d l)
  | _ => 0

noncomputable def directReserve (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  o.F * directWeight P A N o true + o.sa * directWeight P A N o false

/-- The factor two covers the size and its row at a unit. The projection
reserve is the planner's existing member-materialization term. -/
theorem directReserve_unit (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) {fs}
    (unit : o.e = .unit fs) : directReserve P A N o = 2 * o.rr P A N := by
  simp [directReserve,directWeight,Occ.rr,Occ.rdC,Occ.rdW,unit,rd1,Expr.bodyOp?,
    Nat.mul_add,Nat.mul_left_comm]

theorem directReserve_project (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) {x l ds ty}
    (project : o.e = .project x l ds ty) : directReserve P A N o = o.mat P A N := by
  simp [directReserve,directWeight,Occ.mat,Occ.kidC,Occ.kidW,project,Nat.add_mul,Nat.mul_assoc]

theorem directReserve_le (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) :
    directReserve P A N o ≤ Cm * (o.rr P A N + o.mat P A N) := by
  by_cases unit : ∃ fs, o.e = .unit fs
  · obtain ⟨fs,eq⟩ := unit
    rw [directReserve_unit P A N o eq]
    unfold Cm
    omega
  by_cases project : ∃ x l ds ty, o.e = .project x l ds ty
  · obtain ⟨x,l,ds,ty,eq⟩ := project
    rw [directReserve_project P A N o eq]
    unfold Cm
    omega
  have zero (b : Bool) : directWeight P A N o b = 0 := by
    cases hx : o.e <;> first | exact (unit ⟨_,hx⟩).elim | exact (project ⟨_,_,_,_,hx⟩).elim | simp [directWeight,hx]
  simp [directReserve,zero]

/-- The second accepting family has a separate instance catalogue. Its
projections spend a second copy of the materialization allocation. -/
noncomputable def familyReserve (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  match o.e with
  | .project .. => directReserve P A N o
  | _ => 0

/-- The key members actually selected by a list operand of unique or index. -/
def KeySource (w : World) (π τ : Place) : Prop :=
  ∃ l t j ps, (π.expr = .unique l ∨ π.expr = .index l) ∧ ElemFrom w ⟨π.frame,l⟩ t ∧
    ForceOut w t (.val (.inst j)) ∧ keyPlaces w.ctx.prog j = some ps ∧ τ ∈ ps

/-- The selected list elements, including the elements recalled at a zero binder. -/
inductive PendingSource (w : World) : Place → Place → Prop where
  | pick {Φ e l τ} (list : e.picksFrom? = some l ∨ e = .unique l ∨ e = .index l)
      (item : ElemFrom w ⟨Φ,l⟩ (.pending τ.expr τ.frame)) : PendingSource w ⟨Φ,e⟩ τ
  | binder {Φ : Frame} {k l Ψ op τ}
      (bound : Φ.bound[k]? = some ((.pending l Ψ,0),op))
      (item : ElemFrom w ⟨Ψ,l⟩ (.pending τ.expr τ.frame)) : PendingSource w ⟨Φ,.binder k⟩ τ

def PositiveSource (π τ : Place) : Prop :=
  ∃ k j op, π.expr = .binder k ∧ π.frame.bound[k]? = some ((.pending τ.expr τ.frame,j+1),op)

def paidSource (kind : RunKind) (w : World) : Place → Place → Prop :=
  match kind with
  | .query | .must => fun π τ => DirectSource w π τ ∨ KeySource w π τ ∨ PendingSource w π τ ∨ PositiveSource π τ

noncomputable def keyWeight (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  cKey P (o.kidW P A N) o.e * (1 + memMax P A N)

noncomputable def keyReserve (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  o.F * keyWeight P A N o

noncomputable def pendingReserve (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  (cElem0 o.absT o.e + o.F * cPick (o.kidW P A N) o.e) * (1 + rrfaE P A N)

noncomputable def positiveReserve (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  cElem0 o.absT o.e * (1 + rrfaE P A N)

/-- The budget used by each pair of maker classes before counting every
canonical origin twice. A unit size pays for itself and its declared row. -/
noncomputable def mustDirectPrice (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  match o.e with
  | .unit _ => o.rr P A N
  | .project .. => o.mat P A N
  | _ => 0

noncomputable def pickReserve (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  o.F * (cPick (o.kidW P A N) o.e * (1 + rrfaE P A N))

noncomputable def entryReserve (kind : RunKind) (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  match kind with
  | .query => directReserve P A N o + (keyReserve P A N o + pendingReserve P A N o + positiveReserve P A N o)
  | .must => 3 * (mustDirectPrice P A N o + keyReserve P A N o) +
      (3 * pickReserve P A N o + 2 * positiveReserve P A N o)

theorem entryReserve_le (kind : RunKind) (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) :
    entryReserve kind P A N o ≤ Cm * (o.rr P A N + o.mat P A N) := by
  cases kind with
  | query =>
    cases form : o.e <;> first
      | simpa [entryReserve, keyReserve, keyWeight, cKey, pendingReserve, positiveReserve, cElem0, cPick,
          Expr.picksFrom?,form] using directReserve_le P A N o
      | simp [entryReserve, keyReserve, keyWeight, cKey, pendingReserve, positiveReserve, cElem0, cPick,
          Expr.picksFrom?, form, directReserve, directWeight, Occ.mat, Occ.elS, Nat.mul_assoc, Cm]; omega
  | must =>
    cases form : o.e <;>
      simp [entryReserve,mustDirectPrice,keyReserve,keyWeight,cKey,pickReserve,positiveReserve,cElem0,
        cPick,Expr.picksFrom?,form,Occ.mat,Occ.elS,Nat.mul_assoc,Cm] <;> omega

def directSources (kind : RunKind) (w : World) (ch : Key → Key) (π₀ : Place)
    (rec : Place → ARec → Prop) (eligible : Set Place) (source : Place → Place → Prop := DirectSource w) : Set Place :=
  {τ | ∃ π ∈ KCanon kind w ch π₀ rec ∩ eligible, source π τ}

def directOutputs (kind : RunKind) (w : World) (ch : Key → Key) (π₀ : Place)
    (rec : Place → ARec → Prop) (eligible : Set Place) (source : Place → Place → Prop := DirectSource w) : Set Place :=
  {σ | ∃ τ ∈ directSources kind w ch π₀ rec eligible source, (Ids kind w ch π₀ rec τ ∧
    ¬ Canon w ch 0 τ τ) ∧ σ ∈ sourceOutputs w τ}

/-- The only finite data needed are original sources at their paying occurrences.
The budget sums source charges, never lists of finished endpoints. -/
def EntrySourceBudget (kind : RunKind) (w : World) [ReadPolicy w.ctx.prog] (A : Annotations) (N : Nat)
    (ch : Key → Key) (π₀ : Place) (rec : Place → ARec → Prop) (eligible : Set Place) : Prop :=
  ∃ sources : Occ → List (Place × Nat),
    (∀ τ, (Ens kind w ch π₀ τ ∨ ∃ ρ, Ens kind w ch π₀ ρ ∧ Canon w ch 0 ρ τ) →
      ¬ Canon w ch 0 τ τ → ¬ SupWalk w τ → τ ∉ directSources kind w ch π₀ rec eligible (paidSource kind w) →
      ∃ o ∈ occs w.ctx.prog A N, ∃ n, (τ,n) ∈ sources o ∧
        OccSource w A N (KCanon kind w ch π₀ rec) o τ n) ∧
    ∀ o ∈ occs w.ctx.prog A N, ((sources o).map Prod.snd).sum + entryReserve kind w.ctx.prog A N o ≤
      Cm * (o.rr w.ctx.prog A N + o.mat w.ctx.prog A N)

/-- If the occurrence reserves cover every noncanonical, nonsupplied raw source,
the residual source list at each occurrence is empty. -/
theorem EntrySourceBudget.of_paid [policy : ReadPolicy w.ctx.prog] {eligible : Set Place} {N : Nat}
    (direct : ∀ τ, (Ens kind w ch π₀ τ ∨ ∃ ρ, Ens kind w ch π₀ ρ ∧ Canon w ch 0 ρ τ) →
      ¬ Canon w ch 0 τ τ → ¬ SupWalk w τ → τ ∈ directSources kind w ch π₀ rec eligible (paidSource kind w)) :
    EntrySourceBudget kind w A N ch π₀ rec eligible :=
  ⟨fun _ => [], fun τ raw nc ns no => (no (direct τ raw nc ns)).elim,
    fun o _ => by simpa using entryReserve_le kind w.ctx.prog A N o⟩

theorem EntrySourceBudget.of_direct [policy : ReadPolicy w.ctx.prog] {eligible : Set Place} {N : Nat}
    (direct : ∀ τ, (Ens kind w ch π₀ τ ∨ ∃ ρ, Ens kind w ch π₀ ρ ∧ Canon w ch 0 ρ τ) →
      ¬ Canon w ch 0 τ τ → ¬ SupWalk w τ → τ ∈ directSources kind w ch π₀ rec eligible) :
    EntrySourceBudget kind w A N ch π₀ rec eligible := by
  apply EntrySourceBudget.of_paid
  intro τ raw nc ns
  obtain ⟨π,k,src⟩ := direct τ raw nc ns
  exact ⟨π,k,by cases kind with | query => exact Or.inl src | must => exact Or.inl src⟩

theorem sourceOutputs_marked [policy : ReadPolicy w.ctx.prog] [ReadCoverage w policy] {p : Occ} {Ψ : Frame} {os : List (Nat × Nat)}
    (F : FamWorld w A L) (E : Demand.Env w A L) (rows : w.rowLimit = L.rows)
    (req : ReqRowsIn w.ctx.req L.rows) (producer : p ∈ occs w.ctx.prog A L.rows)
    (prod : p.prod = true) (site : Site w A Ψ os p.e p.a) (env : EnvOK w A p.W Ψ os p.a True) :
    FinLe (sourceOutputs w ⟨Ψ,p.e⟩) (1 + rrfaE w.ctx.prog A L.rows) := by
  have hn := hN_of_reqRowsIn req
  have rr : AtMost {σ | MayReadOwn w ⟨Ψ,p.e⟩ σ} (p.rrOne w.ctx.prog A L.rows) := by
    by_cases given : ∃ l fb, p.e = .given l fb
    · obtain ⟨l,fb,eq⟩ := given
      exact given_reads_covered E rows.le req eq env.d
    · exact reads_le_rrOne F L.rows hn site (notAbove_refl _) env (fun l fb h => given ⟨l,fb,h⟩)
  have count := cnt_struct F L.rows hn _ p.e p.a p.W Ψ os p.a True
    (Nat.lt_succ_self _) site (notAbove_refl _) env (Or.inl trivial)
  apply (sourceOutputs_of_count rr count).le
  apply Nat.le_trans _ (Nat.le_add_left _ 1)
  unfold rrfaE
  apply Lemma.Bytes.le_foldr_max_of_mem
  exact List.mem_map.mpr ⟨p, producer, by simp only [prod, ite_true]; rfl⟩

theorem OccSource.outputs [policy : ReadPolicy w.ctx.prog] [ReadCoverage w policy] {origins : Set Place} {o : Occ} {τ : Place} {n : Nat} (src : OccSource w A L.rows origins o τ n)
    (F : FamWorld w A L) (E : Demand.Env w A L) (rows : w.rowLimit = L.rows)
    (req : ReqRowsIn w.ctx.req L.rows) (good : GoodP w A τ) (legit : HoldF (LegitA w A) τ.frame) :
    FinLe (sourceOutputs w τ) n := by
  cases src with
  | unit => exact sourceOutputs_size ..
  | member _ defn mem _ =>
    exact (sourceOutputs_member F E rows req defn mem good legit).le (Nat.le_add_left _ _)
  | @element Φ Ψ p os _ producer prod origin site env =>
    exact sourceOutputs_marked F E rows req producer prod site env

/-- Deduplicate all endpoint images by finite union across occurrences and source
slots. Every actual record supplies only its own family path and own reads. -/
theorem EntrySourceBudget.joint [policy : ReadPolicy w.ctx.prog] [ReadCoverage w policy] {eligible : Set Place} (budget : EntrySourceBudget kind w A L.rows ch π₀ rec eligible)
    (paid : FinLe (directOutputs kind w ch π₀ rec eligible (paidSource kind w))
      (((occs w.ctx.prog A L.rows).map (entryReserve kind w.ctx.prog A L.rows)).sum))
    (F : FamWorld w A L) (E : Demand.Env w A L) (rows : w.rowLimit = L.rows)
    (req : ReqRowsIn w.ctx.req L.rows) (exactRec : ∀ τ a, rec τ a → ARec.Rep w τ a)
    (families : ∀ τ a, Ens kind w ch π₀ τ → rec τ a → ReachRec w τ a)
    (frames : ∀ τ, Ids kind w ch π₀ rec τ → ¬ Canon w ch 0 τ τ →
      GoodP w A τ ∧ HoldF (LegitA w A) τ.frame) :
    FinLe (KMat kind w ch π₀ rec ∪ KRead kind w ch π₀ rec)
      (Cm * (rrSum w.ctx.prog A L.rows + matSum w.ctx.prog A L.rows)) := by
  classical
  obtain ⟨sources, assign, charge⟩ := budget
  let outputs := fun (o : Occ) (s : Place × Nat) =>
    {σ | OccSource w A L.rows (KCanon kind w ch π₀ rec) o s.1 s.2 ∧ Ids kind w ch π₀ rec s.1 ∧
      ¬ Canon w ch 0 s.1 s.1 ∧ σ ∈ sourceOutputs w s.1}
  have localBound (o : Occ) (s : Place × Nat) : AtMost (outputs o s) s.2 := by
    by_cases h : OccSource w A L.rows (KCanon kind w ch π₀ rec) o s.1 s.2 ∧ Ids kind w ch π₀ rec s.1 ∧ ¬ Canon w ch 0 s.1 s.1
    · obtain ⟨good, legit⟩ := frames _ h.2.1 h.2.2
      exact (h.1.outputs F E rows req good legit).mono (fun _ hσ => hσ.2.2.2)
    · apply AtMost.none
      intro σ hσ
      exact h ⟨hσ.1,hσ.2.1,hσ.2.2.1⟩
  let outs := fun o => {σ | ∃ s ∈ sources o, σ ∈ outputs o s}
  let cost := fun o => ((sources o).map Prod.snd).sum
  have perOcc (o : Occ) : AtMost (outs o) (cost o) :=
    AtMost.list (sources o) (outputs o) Prod.snd (fun s _ => localBound o s)
  let os := occs w.ctx.prog A L.rows
  have cover := FinLe.union (AtMost.list os outs cost (fun o _ => perOcc o)) paid
  refine (cover.mono ?_).le ?_
  · intro σ mem
    obtain ⟨τ, raw, nc, ns, out⟩ := joint_source E exactRec families mem
    have id : Ids kind w ch π₀ rec τ := raw.elim .inl (fun h => .inr (.inl h))
    by_cases covered : τ ∈ directSources kind w ch π₀ rec eligible (paidSource kind w)
    · exact Or.inr ⟨τ, covered, ⟨id,nc⟩, out⟩
    obtain ⟨o, ho, n, slot, src⟩ := assign τ raw nc ns covered
    exact Or.inl ⟨o, ho, (τ,n), slot, src, id, nc, out⟩
  · rw [← occs_rest_sum, ← List.sum_map_add]
    exact BoundProof.list_sum_le _ _ _ charge

/-- Inside a zero-row region all captured binders have accepting provenance. -/
theorem rooted_must_site {u : World} {τ : Place} (frame : HoldF (CWM w u A) τ.frame)
    (hasRoot : ∃ i, RootAt (Place.path τ) i) : HoldF (LegitA w A) τ.frame := by
  let k := Place.path τ
  let n := innerOf k
  have inner : Innermost k n := innermost_innerOf k
  rcases inner with ⟨-, none⟩ | ⟨root, last⟩
  · obtain ⟨i,hi⟩ := hasRoot
    exact (none i hi).elim
  · have len : (k.take n).length = n := List.length_take_of_le root.le_length
    exact MustSplit.siteFrame frame (legit_of_lpm_own (lpm_of_cwm frame) root.take
      ⟨List.take_prefix n k, by rw [len]; exact Or.inr ⟨root,last⟩⟩)

theorem noncanonical_must_site {u : World} {τ : Place} (frame : HoldF (CWM w u A) τ.frame)
    (nc : ¬ Canon w ch 0 τ τ) : HoldF (LegitA w A) τ.frame := by
  apply rooted_must_site frame
  by_contra no
  exact nc (.stop fun i h => (no ⟨i,h⟩).elim)

end Lemma.Link.QueryTop
