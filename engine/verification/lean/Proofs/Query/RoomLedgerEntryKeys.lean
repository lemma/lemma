module
public import Proofs.Query.RoomLedgerEntryCharges

/-! Charge widening key members at their unique or index occurrence. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW
  Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Link.RoomCount
  Lemma.Link.RoomCount.CntS Lemma.Link.QueryWorld

theorem memRF_le_memMax {P : Program} [ReadPolicy P] {d l : Nat} {D : Definition} {m : MemberDecl}
    (defn : P.definitions[d]? = some D) (mem : D.member l = some m) (A : Annotations) (N : Nat) :
    memRF P A N d l ≤ memMax P A N := by
  obtain ⟨hm,rfl⟩ := member_mem_label mem
  apply Lemma.Bytes.le_foldr_max_of_mem
  apply List.mem_flatMap.mpr
  exact ⟨(D,d), List.mem_zipIdx_iff_getElem?.mpr defn, List.mem_map_of_mem hm⟩

/-- Count distinct key places across all element choices in this frame, then all
semantic outputs of each declared member. No single record or table is fixed. -/
theorem key_outputs_of_kids {w : World} [policy : ReadPolicy w.ctx.prog] [ReadCoverage w policy]
    {A : Annotations} {L : Limits} {o : Occ} {Φ : Frame}
    {safe : Place → Prop} (F : FamWorld w A L) (E : Demand.Env w A L) (rows : w.rowLimit = L.rows)
    (req : ReqRowsIn w.ctx.req L.rows)
    (frames : ∀ τ, safe τ → GoodP w A τ ∧ HoldF (LegitA w A) τ.frame)
    (getKids : (∀ l fb, o.e ≠ .given l fb) → ∀ i p, o.e.parts[i]? = some p →
      (o.e.bodyOp? = none ∨ i = 0) → CntB w ⟨Φ,p⟩ (o.kidW w.ctx.prog A L.rows i)) :
    AtMost (directAt w safe ⟨Φ,o.e⟩ (KeySource w)) (keyWeight w.ctx.prog A L.rows o) := by
  by_cases key : ∃ l, o.e = .unique l ∨ o.e = .index l
  · have kids := getKids (by obtain ⟨l,h | h⟩ := key <;> simp [h])
    let seeds := {τ : Place | KeySource w ⟨Φ,o.e⟩ τ ∧ safe τ}
    have bound : AtMost seeds (cKey w.ctx.prog (o.kidW w.ctx.prog A L.rows) o.e) :=
      (key_atMost kids).mono (fun _ h => h.1) le_rfl
    apply (bound.biUnion (f := sourceOutputs w) (n := 1 + memMax w.ctx.prog A L.rows) ?_).mono
    · exact fun σ ⟨τ,src,ok,out⟩ => ⟨τ,⟨src,ok⟩,out⟩
    · exact le_rfl
    · rintro τ ⟨⟨l,t,j,ps,-,-,-,keys,member⟩,safeMember⟩
      obtain ⟨D,k,m,hd,-,hm,rfl⟩ := Lemma.Ir.keyPlaces_mem keys member
      obtain ⟨hg,hl⟩ := frames _ safeMember
      exact (sourceOutputs_member F E rows req hd hm hg hl).le ((memRF_le_memMax hd hm A L.rows).trans (Nat.le_add_left _ _))
  · apply AtMost.none
    rintro σ ⟨τ,⟨l,t,j,ps,form,-⟩,-⟩
    exact key ⟨l,form⟩

theorem key_site_outputs {c : Ctx} {A : Annotations} {L : Limits} [policy : ReadPolicy c.prog] [ReadCoverage (c.widening A L) policy]
    {o : Occ} {Φ : Frame}
    {safe : Place → Prop} (setup : Setup c A L) (pos : PosOK (c.widening A L) A o Φ)
    (good : GoodF (c.widening A L) A Φ) (legit : HoldF (LegitA (c.widening A L) A) Φ)
    (frames : ∀ τ, safe τ → GoodP (c.widening A L) A τ ∧ HoldF (LegitA (c.widening A L) A) τ.frame) :
    AtMost (directAt (c.widening A L) safe ⟨Φ,o.e⟩ (KeySource (c.widening A L)))
      (keyWeight c.prog A L.rows o) := by
  obtain ⟨d,Γ,ns,os,occ,ty,wide,-⟩ := pos
  have site : Site (c.widening A L) A Φ os o.e o.a := ⟨⟨Γ,ns,d ▸ occ,ty⟩,good,legit⟩
  exact key_outputs_of_kids (w := c.widening A L) (o := o) (Φ := Φ) (policy := policy) (famW_widening setup) (env_widening setup) rfl setup.intake.2.2 frames
    (fun ng => routeKids (famW_widening setup) L.rows (hN_of_reqRowsIn setup.intake.2.2)
      site ng (wide _) (conc := false) (fun h => by cases h))

theorem widening_key_outputs {c : Ctx} {A : Annotations} {L : Limits} [policy : ReadPolicy c.prog] [ReadCoverage (c.widening A L) policy]
    {es : List Entry}
    {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}
    (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (choice : ClassChoice (c.widening A L) ch) (rep : ∀ τ a, rec τ a → ARec.Rep (c.widening A L) τ a) :
    FinLe (directOutputs .query (c.widening A L) ch e.place rec Set.univ (KeySource (c.widening A L)))
      (((occs c.prog A L.rows).map (keyReserve c.prog A L.rows)).sum) := by
  refine widening_occurrence_outputs setup total entry choice rep _ ?_
    (fun o _ => keyWeight c.prog A L.rows o) _ ?_ ?_
  · rintro π τ ⟨l,t,j,ps,h | h,-⟩ <;> simp [h]
  · intro o fs card marked slots
    simpa [keyReserve] using Nat.mul_le_mul_right (keyWeight c.prog A L.rows o) card
  · intro o Ψ pos good legit
    apply key_site_outputs setup pos good legit
    intro τ h
    obtain ⟨hg,hf⟩ := ids_cw_widening setup total entry choice rep h.1
    exact ⟨hg,legitA_of_cw hf⟩

end Lemma.Link.QueryTop
