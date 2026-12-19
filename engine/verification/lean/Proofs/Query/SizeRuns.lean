module

public import Proofs.Query.SizeSearchTree
public import Proofs.QueryLateMade

/-! **The nodes of a search are runs of the rule** (`nodes_le_runs`): what the search tries at a place is
what `World.Tries` says, so each node of its tree is another run (`RuleRun`) of the rule of the place. The
search is of a round of `must` or of `query`, and the runs are of the world that they follow (`Seen`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryTable Lemma.Link.HeapSpec

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}

/-- What a world of a round says holds in the world that the rounds follow. -/
structure Seen (w : Late.World) (w₀ : World) (A : Annotations) (S : Start) : Prop where
  ctx : w₀.ctx = w.ctx
  out : ∀ {π o}, Late.GoodP w A π → Late.MayOut w π o → MayOut w₀ π o
  elem : ∀ {π t}, Late.GoodP w A π → Late.ElemFrom w π t → ElemFrom w₀ π t
  top : ∀ {π}, Late.GoodP w A π → (Late.MayBePresent w π ↔ MayBePresent w₀ π)
  made : ∀ {π}, Late.MadeP w A S π → MadeP w₀ A S π
  inst : ∀ {i}, Late.MadeI w A S i → MadeI w₀ A S i
  table : Late.MadeTable w A S

/-- A value that a good place may have is scalar, a list or an instance. -/
theorem value_kind (F : FamWorld w A) {π : Place} (hg : Late.GoodP w A π) {v : Value}
    (h : Late.MayOut w π (.val v)) : v.Rigid ∨ v.IsListLike ∨ ∃ i, v = .inst i := by
  by_cases hr : v.Rigid
  · exact .inl hr
  refine .inr ?_
  by_cases hs : π.expr.IsSizeOf
  · obtain ⟨m, u, he⟩ := Rank.RKA.sizeOf_of hs
    obtain ⟨Φ, e⟩ := π
    simp only at he
    subst he
    exact absurd (QuerySimGiven.mayOut_sizeOf_scalar (h.sound F.sound) _ rfl) hr
  · obtain ⟨d, Γ, a, hP⟩ := good_placeTyW hg
    obtain ⟨T, hT⟩ := infra.occTyped w.ctx A d Γ π.expr a F.hyp.setup hP.1 hs
    cases TS.mayOut_ok F.hyp (h.sound F.sound) v rfl hr d Γ a hP T hT with
    | scalar h => exact absurd (TS.ofElem_rigid _ _ h) hr
    | list => exact .inl ⟨_, rfl⟩
    | keyed => exact .inl ⟨_, rfl⟩
    | keyedList => exact .inl ⟨_, rfl⟩
    | inst => exact .inr ⟨_, rfl⟩
    | row => exact .inr ⟨_, rfl⟩

/-- A value of the parts of an exact record is one that its place may have. -/
theorem parts_may {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) {o : Outcome}
    (ho : o ∈ partOuts a.rep.parts) (hl : ∀ p, a.rep = .top p → ∀ v, o = .val v → ¬ v.IsListLike) :
    ∃ v, o = .val v ∧ ¬ v.Rigid ∧ Late.MayOut w ρ o := by
  obtain ⟨v, rfl, ⟨j, rfl, hj⟩ | hv | hv⟩ := partOuts_cases ho
  · exact ⟨_, rfl, fun hr => Value.Rigid.ne_inst hr j rfl, (h.insts j).mpr hj⟩
  · have hk := h.listsLike v hv
    refine ⟨v, rfl, Decide.listLike_not_rigid hk, (h.lists v hk).mpr ?_⟩
    rcases hr : a.rep with p | r | ⟨f, p⟩
    · exact absurd hk (hl p hr v rfl)
    · rw [hr] at hv; simp [ARep.parts, AParts.empty] at hv
    · rw [hr] at hv; exact hv
  · obtain ⟨h1, h2, h3⟩ := h.otherKind v hv
    exact ⟨v, rfl, h1, (h.other v h1 h2 h3).mpr hv⟩

/-- **What the search tries at a place is what the runs try.** -/
theorem tries_of_witness (F : FamWorld w A) (hs : Seen w w₀ A S) {π ρ : Place} {a : ARec}
    (hr : Late.ARec.Rep w ρ a) (hm : Late.MadeP w A S ρ) {m : Mode}
    (hc : m = .cond → ∃ d bs ty, π.expr = .choose d bs ty) {o : Outcome}
    (ho : o ∈ witnesses w.ctx ρ a.rep m) : w₀.Tries A S π ρ o := by
  have hg := hm.1
  rcases hrep : a.rep with p | r | ⟨f, p⟩
  · have hp := (hs.top hg).mp (hr.top.mp ⟨p, hrep⟩)
    refine .inr ⟨hp, ?_⟩
    have part : o ∈ partOuts p → ∃ i, o = .val (.inst i) ∧ MayOut w₀ ρ o ∧ MadeI w₀ A S i := by
      intro h
      have hnl : ∀ v, o = .val v → ¬ v.IsListLike := by
        rintro v rfl hl
        obtain ⟨u, hu, ⟨j, rfl, hj⟩ | hv | hv⟩ := partOuts_cases h <;> cases hu
        · obtain ⟨ts, hts⟩ := hl
          simp [Value.asList?] at hts
        · rw [hr.topLists p hrep] at hv; cases hv
        · exact (hr.otherKind v (by rw [hrep]; exact hv)).2.1 hl
      obtain ⟨v, rfl, hnr, hv⟩ := parts_may hr (by rw [hrep]; exact h) fun _ _ => hnl
      rcases value_kind F hg hv with h | h | ⟨i, rfl⟩
      · exact absurd h hnr
      · exact absurd h (hnl v rfl)
      · exact ⟨i, rfl, hs.out hg hv, hs.inst (FrameHold.HoldV.inst_inv ((Late.kept_of F.ranked hs.table).out hm hv)).holds⟩
    rw [hrep] at ho
    rw [hs.ctx]
    cases m with
    | pass =>
      rcases List.mem_cons.mp ho with h | h
      · exact .inl h
      · exact .inr (.inr (part h))
    | values => exact .inr (.inr (part ho))
    | cond =>
      simp only [witnesses, List.mem_cons] at ho
      rcases ho with h | h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨hc rfl, _, h⟩)
      · exact .inr (.inl ⟨hc rfl, _, h⟩)
      · exact .inr (.inr (part h))
  · have hnp : ¬ MayBePresent w₀ ρ := fun h => by
      obtain ⟨p, hp⟩ := hr.top.mpr ((hs.top hg).mpr h)
      rw [hrep] at hp; cases hp
    rw [hrep] at ho
    simp only [witnesses, List.mem_singleton] at ho
    subst ho
    exact .inl ⟨hnp, .inl ⟨r, rfl, hs.out hg (((hr.single r hrep).2 _).mpr rfl)⟩⟩
  · have hnp : ¬ MayBePresent w₀ ρ := fun h => by
      obtain ⟨p, hp⟩ := hr.top.mpr ((hs.top hg).mpr h)
      rw [hrep] at hp; cases hp
    refine .inl ⟨hnp, ?_⟩
    have part : o ∈ partOuts p → ∃ v, o = .val v ∧ MayOut w₀ ρ o := fun h => by
      obtain ⟨v, hv, -, hm⟩ := parts_may hr (by rw [hrep]; exact h) fun q hq => by
        rw [hrep] at hq; cases hq
      exact ⟨v, hv, hs.out hg hm⟩
    have fin : o ∈ (if f then [finalWitness w.ctx ρ] else []) ++ partOuts p →
        (∃ v, o = .val v ∧ MayOut w₀ ρ o) ∨ (o = w₀.ctx.raise ρ.frame .listNotEmpty ∧
          ∃ o', MayOut w₀ ρ o' ∧ o'.NoValue) := fun h => by
      rcases List.mem_append.mp h with h | h
      · cases f with
        | false => simp at h
        | true =>
          obtain ⟨o', h1, h2⟩ := (hr.plain true p hrep).2.mpr rfl
          rw [hs.ctx]
          exact .inr ⟨by simpa [finalWitness] using h, o', hs.out hg h1, h2⟩
      · exact .inl (part h)
    rw [hrep] at ho
    cases m with
    | pass => exact fin ho
    | cond => exact fin ho
    | values => exact .inl (part ho)

theorem forall₂_mem_right_dup {α : Type} {R : Nat → α → Prop} :
    ∀ {xs : List Nat} {A : List α}, List.Forall₂ R xs A → ∀ {a : α}, a ∈ A → ∃ i ∈ xs, R i a
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab hr, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨i, hi, hr'⟩ := forall₂_mem_right_dup hr h
      exact ⟨i, List.mem_cons_of_mem _ hi, hr'⟩

/-- A list related one to one to a list of distinct ids, by a relation injective on the right, is
distinct. -/
theorem nodup_forall₂_inj {α : Type} {R : Nat → α → Prop}
    (hinj : ∀ i j a, R i a → R j a → i = j) :
    ∀ {xs : List Nat} {A : List α}, List.Forall₂ R xs A → xs.Nodup → A.Nodup
  | _, _, .nil, _ => List.nodup_nil
  | _ :: _, _ :: _, .cons hr hrs, hn => by
    rw [List.nodup_cons] at hn ⊢
    refine ⟨fun ha => ?_, nodup_forall₂_inj hinj hrs hn.2⟩
    obtain ⟨i', hi', hr'⟩ := forall₂_mem_right_dup hrs ha
    exact hn.1 (hinj _ _ _ hr hr' ▸ hi')

/-- **The values of parts are distinct** when each list of the parts holds a value once, the lists
hold list-like values and the others neither list-like values nor instances. -/
theorem partOuts_nodup_of_nodup {q : AParts} (hI : q.insts.Nodup) (hL : q.lists.Nodup)
    (hO : q.other.Nodup) (hlists : ∀ v ∈ q.lists, v.IsListLike)
    (hother : ∀ v ∈ q.other, ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j) : (partOuts q).Nodup := by
  unfold partOuts
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hI.map fun a b h => by simpa using h, hL.map fun a b h => by simpa using h, ?_⟩,
    hO.map fun a b h => by simpa using h, ?_⟩
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_map] at hx hy
    obtain ⟨j, -, rfl⟩ := hx
    obtain ⟨v, hv, hve⟩ := hy
    cases hve
    obtain ⟨ts, hts⟩ := hlists _ hv
    simp [Value.asList?] at hts
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_append, List.mem_map] at hx hy
    obtain ⟨v, hv, rfl⟩ := hy
    rcases hx with ⟨j, -, hj⟩ | ⟨v', hv', hv'e⟩
    · cases hj
      exact (hother _ hv).2 j rfl
    · cases hv'e
      exact (hother _ hv).1 (hlists _ hv')

/-- **The values of the parts of a rep of the Rust are distinct**: each set of ids holds an id once,
the heap has one cell per value (`WfHeap`), and an instance, a list and another value are apart. -/
theorem partOuts_nodup_of_partsRep {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {p : eval.query.table.Parts} {q : AParts}
    (hp : PartsRep nodes heap p q) (hlists : ∀ v ∈ q.lists, v.IsListLike)
    (hother : ∀ v ∈ q.other, ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j) : (partOuts q).Nodup := by
  obtain ⟨⟨ls, hls, hl⟩, ⟨is, his, hi⟩, ⟨os, hos, ho⟩⟩ := hp
  have hinjV : ∀ i j (v : Value), ValueRep nodes heap i v → ValueRep nodes heap j v → i = j :=
    fun i j v => QueryTable.valueRep_inj hw i j v
  exact partOuts_nodup_of_nodup
    (nodup_forall₂_inj (R := fun i j => ValueRep nodes heap i (.inst j))
      (fun i j a hi hj => hinjV i j _ hi hj) hi his.2.1)
    (nodup_forall₂_inj hinjV hl hls.2.1) (nodup_forall₂_inj hinjV ho hos.2.1) hlists hother

/-- The witnesses of the rep of the Rust are distinct. -/
theorem witnesses_nodup {ns : List ir.program.Node} {h : eval.heap.Heap} (hw : WfHeap ns h)
    {r : eval.query.table.Rep} {ρ : Place} {a : ARec} (hR : RepRep ns h r a.rep)
    (hr : Late.ARec.Rep w ρ a) (c : Ctx) (m : Mode) : (witnesses c ρ a.rep m).Nodup := by
  have hp : (partOuts a.rep.parts).Nodup := by
    have hl := hr.listsLike
    have ho : ∀ v ∈ a.rep.parts.other, ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j :=
      fun v hv => ⟨(hr.otherKind v hv).2.1, (hr.otherKind v hv).2.2⟩
    rcases hrep : a.rep with p | x | ⟨f, p⟩ <;> rw [hrep] at hR hl ho
    · cases r <;> simp only [RepRep] at hR
      exact partOuts_nodup_of_partsRep hw hR hl ho
    · simp [ARep.parts, AParts.empty, partOuts]
    · cases r <;> simp only [RepRep] at hR
      exact partOuts_nodup_of_partsRep hw hR.2 hl ho
  have hv : ∀ o ∈ partOuts a.rep.parts, (∃ v, o = .val v) ∧ ∀ b, o ≠ .val (.bool b) := by
    intro o ho
    obtain ⟨v, rfl, hk⟩ := partOuts_cases ho
    refine ⟨⟨v, rfl⟩, ?_⟩
    rintro b hb
    cases hb
    rcases hk with ⟨j, hj, -⟩ | hk | hk
    · cases hj
    · exact bool_not_listLike b (hr.listsLike _ hk)
    · exact (hr.otherKind _ hk).1 (.scalar (by simp [view]))
  have ne : ∀ q, (c.raise ρ.frame q) ∉ partOuts a.rep.parts := by
    intro q h
    obtain ⟨⟨v, hv⟩, -⟩ := hv _ h
    cases hv
  have nb : ∀ b, (.val (.bool b)) ∉ partOuts a.rep.parts := fun b h => (hv _ h).2 b rfl
  rcases hrep : a.rep with p | x | ⟨f, p⟩ <;> rw [hrep] at hp ne nb <;>
    simp only [ARep.parts] at hp ne nb
  · cases m <;> simp_all [witnesses, presentWitness, Ctx.raise]
  · cases m <;> simp [witnesses]
  · cases m <;> cases f <;> simp_all [witnesses, finalWitness, Ctx.raise]

/-! ## The nodes -/

/-- An entry without its reads. -/
def unread (e : Entry) : Entry := { e with reads := [] }

theorem ofEntries_unread (es : List Entry) : Memo.ofEntries (es.map unread) = Memo.ofEntries es := by
  funext q
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold Memo.ofEntries at ih ⊢
    simp only [List.map_cons, List.find?_cons]
    by_cases h : e.place = q
    · simp [unread, h]
    · simpa [unread, h] using ih

/-- The outcomes of a node of the search. -/
def nodeRun' (F : List Entry) (gs : List LFrame) : List Entry := F.map unread ++ gs.filterMap chosenE

theorem ofEntries_node (F : List Entry) (gs : List LFrame) :
    Memo.ofEntries (nodeRun' F gs) = Memo.ofEntries (nodeEntries F gs) := by
  have h : (gs.filterMap chosenE).map unread = gs.filterMap chosenE := by
    rw [List.map_filterMap]
    congr 1
    funext f
    unfold chosenE
    cases f.ws[f.t]? <;> rfl
  rw [← ofEntries_unread (nodeEntries F gs)]
  simp [nodeRun', nodeEntries, h]

/-- What a node of the search says, with the places of its sets made. -/
structure Searched (w : Late.World) (w₀ : World) (A : Annotations) (S : Start) (π : Place) (m : Mode)
    (ps : List Place) (F : List Entry) : Prop where
  seen : Seen w w₀ A S
  cond : m = .cond → ∃ d bs ty, π.expr = .choose d bs ty
  ps : ∀ ρ ∈ ps, Late.MadeP w A S ρ
  fixed : ∀ e ∈ F, Late.MadeP w A S e.place

variable {look : eval.query.astep.Look} {heap : eval.heap.Heap} {ps : List Place}
  {R : Place → ARec} {place : eval.outcome.Place} {π : Place} {mode : eval.query.astep.Mode}
  {fixedR : List eval.outcome.Entry} {F : List Entry}

theorem fixed_trial (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hS : Searched w w₀ A S π (modeOf' mode) ps F) : Trial w₀ A S π (F.map unread) where
  nodup := by simpa [Function.comp_def, unread] using P.fix.nodup
  made := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact hS.seen.made (hS.fixed x hx)
  tries := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact tries_of_witness P.env.fam hS.seen (P.fix.recs x hx) (hS.fixed x hx) hS.cond
      (P.fix.wit x hx)
  reads := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    rfl

/-- **A node of the search is a run of the rule.** -/
theorem node_run (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hS : Searched w w₀ A S π (modeOf' mode) ps F) : ∀ gs : List LFrame, Reach P.loop.K gs →
      RuleRun w₀ A S π (F.map unread) (nodeRun' F gs) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => exact fun _ => by simpa [nodeRun'] using RuleRun.start
  | append_singleton pre f ih =>
    intro hr
    obtain ⟨hp, hk, ht⟩ := reachFrom_snoc_inv hr
    obtain ⟨hq, hps, hws, -⟩ := kindOf_branch hk
    obtain ⟨M', rs, o, hx, hst, hfm⟩ := stepRes_need hq (P.total pre hp)
    have he : nodeRun' F (pre ++ [f]) = nodeRun' F pre ++ [⟨f.p, f.ws[f.t], []⟩] := by
      simp [nodeRun', chosenE, List.getElem?_eq_getElem ht]
    rw [he]
    refine (ih hp).next ?_ (hS.seen.made (hS.ps _ hps)) ?_
    · rw [hS.seen.ctx, ofEntries_node]
      refine ⟨(firstMissing_some hfm).2, M', rs, o, hx, hst, ?_⟩
      clear hst hk hws hq ih he
      revert hfm
      induction rs with
      | nil => intro h; simp [firstMissing] at h
      | cons r rs ih =>
        intro h
        simp only [firstMissing] at h
        split at h
        · cases h; exact ⟨[], rs, rfl, by simp, by simp⟩
        · rename_i hn
          obtain ⟨a, b, rfl, h1, h2⟩ := ih h
          have hne : f.p ≠ r := fun e => hn (e ▸ (firstMissing_some h).2)
          exact ⟨r :: a, b, rfl, by simp [h1, hne], by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hn
            · exact h2 x hx⟩
    · refine tries_of_witness P.env.fam hS.seen (P.recs _ hps) (hS.ps _ hps) hS.cond
        (m := modeOf' mode) ?_
      have h : ∀ ws, f.ws = ws → f.ws[f.t] ∈ ws := fun _ e => e ▸ List.getElem_mem ht
      exact h _ hws

theorem node_inj (P : SearchAt w A look heap ps R place π mode fixedR F) :
    ∀ (gs hs pre : List LFrame), ReachFrom P.loop.K pre gs → ReachFrom P.loop.K pre hs →
      gs.filterMap chosenE = hs.filterMap chosenE → gs = hs := by
  have sm : ∀ {f : LFrame} (h : f.t < f.ws.length), chosenE f = some ⟨f.p, f.ws[f.t], []⟩ :=
    fun h => by simp [chosenE, List.getElem?_eq_getElem h]
  intro gs
  induction gs with
  | nil =>
    intro hs pre _ h2 h
    cases h2 with
    | nil => rfl
    | cons _ ht _ => simp [sm ht] at h
  | cons f gs ih =>
    intro hs pre h1 h2 h
    cases h1 with
    | @cons _ _ _ k1 t1 r1 =>
    cases h2 with
    | nil => simp [sm t1] at h
    | @cons _ g hs k2 t2 r2 =>
      have k := k1.symm.trans k2
      obtain ⟨p1, w1, i1⟩ := f
      obtain ⟨p2, w2, i2⟩ := g
      simp only [TNode.branch.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      simp only [List.filterMap_cons, sm t1, sm t2, List.cons.injEq, Entry.mk.injEq] at h
      obtain ⟨⟨-, ho, -⟩, h⟩ := h
      obtain ⟨-, hps, hws, -⟩ := kindOf_branch k1
      have hn : w1.Nodup := by
        obtain ⟨r, -, hrep⟩ := forall₂_mem_right' P.reps.2 hps
        simp only at hws
        rw [hws]
        exact witnesses_nodup P.env.wf.2.2.1 hrep (P.recs _ hps) _ _
      have hi : i1 = i2 := (List.Nodup.getElem_inj_iff hn).mp ho
      subst hi
      rw [ih hs _ r1 r2 h]

/-- **The nodes of a search are at most the runs of its rule.** -/
theorem nodes_le_runs (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hS : Searched w w₀ A S π (modeOf' mode) ps F)
    (hf : {es | RuleRun w₀ A S π (F.map unread) es}.Finite) :
    nodeCount P.loop ≤ {es | RuleRun w₀ A S π (F.map unread) es}.ncard := by
  refine Set.ncard_le_ncard_of_injOn (nodeRun' F) (fun gs hg => node_run P hS gs hg.1) ?_ hf
  intro gs hg hs hh h
  exact node_inj P gs hs [] hg.1 hh.1 (List.append_cancel_left h)

end Lemma.Size
