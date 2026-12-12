module
public import Proofs.Query.RoomCountCntMustSplitBudget

/-! Charges propagated through the actual list-producing step. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Link.QueryTop Lemma.Link.RoomQ CntS

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

theorem PendingBudget.grow {w ρ k k'} (h : PendingBudget w ρ k)
    (ei : k.ei ≤ k'.ei) (ee : k.ee ≤ k'.ee) (el : k.el ≤ k'.el) (fe : k.fe ≤ k'.fe) :
    PendingBudget w ρ k' :=
  ⟨h.all.mono (fun _ z => z) ei, h.each.mono (fun _ z => z) ee, lt_of_lt_of_le h.nonempty el,
    fun rec hr a ha => (h.families rec hr a ha).mono (fun _ z => z) fe⟩

theorem pending_of_body {w ρ k k'} (h : CntOK w ρ k) (ei : k.v ≤ k'.ei)
    (ee : k.v ≤ k'.ee) (el : 0 < k'.el) (fe : k.fa ≤ k'.fe) :
    PendingBudget w ρ k' := ⟨h.v.mono (fun _ z => z) ei, h.v.mono (fun _ z => z) ee, el,
      fun rec hr a ha => (h.fa rec hr a ha).mono (fun _ z => z) fe⟩

theorem choose_cost (K : Nat → Cnt) {bs : List (Expr × Expr)} {k : Nat}
    (which : k = 0 ∨ ∃ n < bs.length, k = 2 * n + 2) :
    Cnt.Le (K k) (((List.range bs.length).map fun i => K (2 * i + 2)).foldl Cnt.add (K 0)).own := by
  rw [foldl_add]
  simp only [List.map_map, Cnt.Le, Cnt.own]
  rcases which with rfl | ⟨n, hn, rfl⟩
  · simp; omega
  · have mem (f : Cnt → Nat) : f (K (2*n+2)) ∈ (List.range bs.length).map (f ∘ fun i => K (2*i+2)) :=
      List.mem_map.mpr ⟨n, List.mem_range.mpr hn,rfl⟩
    have := List.le_sum_of_mem (mem Cnt.v)
    have := List.le_sum_of_mem (mem Cnt.ei)
    have := List.le_sum_of_mem (mem Cnt.el)
    have := List.le_sum_of_mem (mem Cnt.fa)
    have := le_foldr_max (mem Cnt.ee)
    have := le_foldr_max (mem Cnt.fe)
    omega

/-- All the earlier reads needed for a recorded list are obtained from its producer.
A recorded projection only needs the single member it actually read. -/
theorem recorded_budget (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {Φ : Frame} {x : Expr} {E : Room.Env} {a : Ann} {mode : Bool} (K : Nat → Cnt)
    (parts : ∀ i p, x.parts[i]? = some p → (x.bodyOp? = none ∨ i = 0) →
      ReadBudget (c.accepting A L) es ⟨Φ,p⟩ (K i))
    (map : ∀ l b t n, x = .map l b → SelectedEntry es Φ (.map l b) t (n+1) →
      HasEntry es ⟨Φ.extend (.map l b) t (n+1),b⟩ →
      CntOK (c.accepting A L) ⟨Φ.extend (.map l b) t (n+1),b⟩ (K 1))
    (named : ∀ l D m, x = .name l → c.prog.definitions[Φ.instance.definition]? = some D →
      D.member l = some m → ReadBudget (c.accepting A L) es ⟨Φ.instance.frame l,m.expr⟩ (E.low E.d l))
    (arg : ∀ l fb y Θ, x = .given l fb → Φ.instance.argument l = some (.pending y Θ) →
      ReadBudget (c.accepting A L) es ⟨Θ,y⟩ (E.arg E.d l))
    (project : ∀ p l ds ty j D m, x = .project p l ds ty → Memo.ofEntries es ⟨Φ,p⟩ = some (.val (.inst j)) →
      c.prog.definitions[j.definition]? = some D → D.member l = some m → HasEntry es ⟨j.frame l,m.expr⟩ →
      ReadBudget (c.accepting A L) es ⟨j.frame l,m.expr⟩ (projCnt A E l ds a))
    (i : Nat) (ρ : Place) (original : ListItemAt es i ⟨Φ,x⟩ (.pending ρ.expr ρ.frame)) :
    PendingBudget (c.accepting A L) ρ (cntNode c.prog A L.rows mode E x a K) := by
  obtain ⟨Θ,y⟩ := ρ
  have producer : ItemProducer c.prog es i y Θ ⟨Φ,x⟩ := original.producer hS hT
  cases producer with
  | @literal _ xs ty k item =>
    have child := (parts k _ item (Or.inl rfl)).accepting
    have mem (f : Cnt → Nat) : f (K k) ∈ (List.range xs.length).map (fun i => f (K i)) :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr (List.getElem?_eq_some_iff.mp item).1,rfl⟩
    exact pending_of_body child (List.le_sum_of_mem (mem Cnt.v)) (le_foldr_max (mem Cnt.v))
      (by have := (List.getElem?_eq_some_iff.mp item).1; change 0 < xs.length; omega) (le_foldr_max (mem Cnt.fa))
  | map sel =>
    have child := map _ _ _ _ rfl sel (original.pending hT)
    apply pending_of_body child <;> simp [cntNode, len, Nat.add_mul]
  | @part _ _ _ p k h atPart flow lt item =>
    rcases flow with ⟨a,b,rfl⟩ | ⟨d,bs,ty,rfl,which⟩ | ⟨sub,rfl⟩
    · have input := (parts k p atPart (Or.inl rfl)).pending h ⟨Θ,y⟩ item
      have index := (List.getElem?_eq_some_iff.mp atPart).1
      change k < 2 at index
      have either : k = 0 ∨ k = 1 := by omega
      rcases either with rfl | rfl <;> apply input.grow <;> simp [cntNode]
    · exact ((parts k p atPart (Or.inl rfl)).pending h ⟨Θ,y⟩ item).mono (choose_cost K which)
    · have input := (parts 0 p atPart (Or.inr rfl)).pending h ⟨Θ,y⟩ item
      cases x <;> simp only [SubOf, reduceCtorEq, Option.some.injEq] at sub <;>
        exact input.grow le_rfl le_rfl le_rfl le_rfl
  | fallback lt item =>
    have input := (parts 0 _ rfl (Or.inl rfl)).pending _ ⟨Θ,y⟩ item
    apply input.grow <;> simp [cntNode, Cnt.sup, Cnt.add]
  | argument hx lt item =>
    have input := (arg _ _ _ _ rfl hx).pending _ ⟨Θ,y⟩ item
    apply input.grow <;> simp [cntNode, Cnt.sup]
  | named hd hm lt item =>
    exact ((named _ _ _ rfl hd hm).pending _ ⟨Θ,y⟩ item).grow le_rfl le_rfl le_rfl le_rfl
  | project read hd hm lt item =>
    obtain ⟨r, _, _, _, index, loc, _⟩ := item.entry
    have input := (project _ _ _ _ _ _ _ rfl read hd hm ⟨r, List.mem_of_getElem? index, loc⟩).pending _ ⟨Θ,y⟩ item
    have pos := (parts 0 _ rfl (Or.inl rfl)).operand _ read
    apply input.grow <;> simp [cntNode, Cnt.scale, Cnt.sup, Cnt.own, Cnt.one, Nat.le_mul_of_pos_left _ pos]

/-- A nonzero projection multiplier is justified by the actual widening read. -/
theorem recorded_operand (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {Φ : Frame} {x : Expr} {E : Room.Env} {a : Ann} {mode : Bool} (K : Nat → Cnt)
    (parts : ∀ i p, x.parts[i]? = some p → x.bodyOp? = none →
      ReadBudget (c.accepting A L) es ⟨Φ,p⟩ (K i))
    (named : ∀ l D m, x = .name l → c.prog.definitions[Φ.instance.definition]? = some D →
      D.member l = some m → ReadBudget (c.accepting A L) es ⟨Φ.instance.frame l,m.expr⟩ (E.low E.d l))
    {j : Instance} (op : Memo.ofEntries es ⟨Φ,x⟩ = some (.val (.inst j))) :
    0 < (cntNode c.prog A L.rows mode E x a K).v := by
  obtain ⟨r, hr, loc⟩ := BoundProof.hasEntry_of_memo op
  have jout := Memo.ofEntries_of_mem hT.1.1 hr
  rw [loc, op] at jout
  obtain ⟨i, index⟩ := List.mem_iff_getElem?.mp hr
  have step := hT.1.2 i r index
  rw [loc, ← Option.some.inj jout] at step
  generalize r.reads = rs at step
  cases x <;> try solve | simp [cntNode, Cnt.sup, Cnt.own, Cnt.one]
  case «name» l =>
    cases step with
    | «name» hd hm read => exact (named _ _ _ rfl hd hm).operand _ (Memo.ofEntries_prefix read)
  case choose d bs ty =>
    cases step with
    | choose h =>
      rcases chooses_out h with ⟨p, _, read, frame, branch⟩ | no
      · obtain ⟨Ψ,x⟩ := p
        dsimp only at frame branch
        subst Ψ
        rcases branch with rfl | branch
        · exact lt_of_lt_of_le ((parts 0 _ rfl rfl).operand _ (Memo.ofEntries_prefix read)) (choose_cost K (Or.inl rfl)).1
        · rw [List.map_reverse, List.mem_reverse] at branch
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp branch
          obtain ⟨n, ix⟩ := List.mem_iff_getElem?.mp hb
          exact lt_of_lt_of_le ((parts (2*n+2) _ (by rw [choose_parts, ix]; rfl) rfl).operand _ (Memo.ofEntries_prefix read))
            (choose_cost K (Or.inr ⟨n,(List.getElem?_eq_some_iff.mp ix).1,rfl⟩)).1
      · exact (no _ rfl).elim

end Lemma.Link.RoomCount.MustSplit
