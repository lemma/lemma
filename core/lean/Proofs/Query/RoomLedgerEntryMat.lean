module
public import Proofs.Query.RoomLedgerEntryRecords
public import Proofs.Query.RoomCountCntVisitReads

/-! Materialized endpoints at the original member place, across the finished tables of a
widening entry. Each endpoint selects its own finished record and table. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW
  Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Link.RoomCount
  Lemma.Link.RoomCount.CntS Lemma.Link.QueryWorld

variable {ctx : eval.context.Ctx} {c : Ctx} {A : Annotations} {L : Limits} {e : Entry}

/-- Semantic outputs at the original place, including the place itself. Family
paths are taken after undoing materialization, even across different tables. -/
def sourceOutputs (w : World) (τ : Place) : Set Place :=
  {σ | MayReadOwn w τ σ ∨ Relation.ReflTransGen (FamStep w) τ σ}

theorem sourceOutputs_of_count {w : World} {τ : Place} {k : Cnt} {n : Nat}
    (reads : AtMost {σ | MayReadOwn w τ σ} n) (count : CntOK w τ k) :
    FinLe (sourceOutputs w τ) (n + k.fa) :=
  FinLe.union reads (finLe_of_subsets (S := {σ | Relation.ReflTransGen (FamStep w) τ σ}) count.reach)

theorem sourceOutputs_size (w : World) (Φ : Frame) (m u : Nat) :
    FinLe (sourceOutputs w ⟨Φ, .sizeOf m u⟩) 2 := by
  apply (FinLe.union (show FinLe _ 1 from size_reads_atMost (w := w) (Φ := Φ) (m := m) (u := u))
    (show FinLe _ 1 from AtMost.singleton (⟨Φ, .sizeOf m u⟩ : Place))).mono
  rintro σ (hr | path)
  · exact Or.inl hr
  · rcases Relation.ReflTransGen.cases_head path with eq | ⟨ρ, step, -⟩
    · exact Or.inr eq.symm
    · exact (famStep_none (Φ := Φ) (e := .sizeOf m u) (fun _ h => h) rfl
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) ρ step).elim

/-- A source count covers the union of family endpoints of all its selected records.
Materialization transports the entire family path back to the original source. -/
theorem entryFinRec_families {τ : Place} {k : Cnt} (setup : Setup c A L)
    (good : GoodP (c.widening A L) A τ) (count : CntOK (c.widening A L) τ k) :
    FinLe {σ | ∃ a, EntryFinRec ctx c A L e τ a ∧ σ ∈ a.families} k.fa := by
  apply finLe_of_subsets
  intro s hs
  apply count.reach
  intro σ mem
  obtain ⟨a, ⟨W, heap, ps, T, -, -, -, rep, fam, fin⟩, image⟩ := hs σ mem
  exact reachRec_finRec (env_widening setup).hyp rep fam (matCanon_of fam rep.table.2.1)
    τ good a fin σ image

/-- The declared member site pays for all own reads and all family paths of its
original frame, also when the accepting entry was reached through a foreign binder. -/
theorem sourceOutputs_member {w : World} {j : Instance} {l : Nat} {D : Definition} {m : MemberDecl}
    (F : FamWorld w A L) (E : Demand.Env w A L) (rows : w.rowLimit = L.rows)
    (req : ReqRowsIn w.ctx.req L.rows)
    (defn : w.ctx.prog.definitions[j.definition]? = some D) (member : D.member l = some m)
    (good : GoodP w A ⟨j.frame l, m.expr⟩) (legit : HoldF (LegitA w A) (j.frame l)) :
    FinLe (sourceOutputs w ⟨j.frame l, m.expr⟩) (memRF w.ctx.prog A L.rows j.definition l) := by
  let τ : Place := ⟨j.frame l, m.expr⟩
  let o := rootOcc w.ctx.prog A L.rows j.definition m.expr (A.member j.definition l)
  have hN := hN_of_reqRowsIn req
  have typed := goodP_instTyW good
  have site := member_site (goodF_instance good.inv.2) typed legit.instance' defn member
  have env := envOK_root F L.rows hN rows.le j.definition (j.frame l) rfl rfl
    site.gf site.lg (TS.frameW_member typed l) o.a
  have count : CntOK w τ (cnt w.ctx.prog A L.rows o.W o.e o.a) :=
    cnt_struct F L.rows hN _ o.e o.a o.W (j.frame l) [] o.a True (Nat.lt_succ_self _)
      site (notAbove_refl _) env (Or.inl trivial)
  have reads : AtMost {σ | MayReadOwn w τ σ} (o.rrOne w.ctx.prog A L.rows) := by
    by_cases given : ∃ k fb, o.e = .given k fb
    · obtain ⟨k, fb, eq⟩ := given
      exact given_reads_at_occurrence E rows.le req eq rfl
    · exact reads_le_rrOne F L.rows hN site (notAbove_refl _) env (fun k fb eq => given ⟨k, fb, eq⟩)
  unfold memRF
  rw [defn, Option.bind_some, member]
  exact sourceOutputs_of_count reads count

/-- At a projected member the one source and the union of its final read and family
images fit the planner's member charge, including a bound or supplied given. -/
theorem entryFinRec_member {es : List Entry} {ch : Key → Key} {j : Instance} {l : Nat}
    {D : Definition} {m : MemberDecl} (setup : Setup c A L)
    (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (choice : ClassChoice (c.widening A L) ch)
    (defn : c.prog.definitions[j.definition]? = some D) (member : D.member l = some m)
    (ens : Ens .query (c.widening A L) ch e.place ⟨j.frame l, m.expr⟩) :
    let τ : Place := ⟨j.frame l, m.expr⟩
    FinLe {σ | σ = τ ∨ ∃ a, EntryFinRec ctx c A L e τ a ∧ σ ∈ a.reads ++ a.families}
      (1 + memRF c.prog A L.rows j.definition l) := by
  intro τ
  obtain ⟨good, frame⟩ := ids_cw_widening setup total entry choice
    (fun _ _ (ha : EntryFinRec ctx c A L e _ _) => ha.exact) (ids_of_ens ens)
  have cover := sourceOutputs_member (famW_widening setup) (env_widening setup) rfl
    setup.intake.2.2 defn member good (legitA_of_cw frame)
  apply (cover.mono ?_).le (Nat.le_add_left _ _)
  rintro σ (rfl | ⟨a, selected, image⟩)
  · exact Or.inr .refl
  · rcases List.mem_append.mp image with hr | hf
    · exact Or.inl (selected.exact.readsOwn σ hr)
    · exact Or.inr (EntryRunRec.reach selected (env_widening setup).hyp good σ hf)

end Lemma.Link.QueryTop
