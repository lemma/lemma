module
public import Proofs.Query.SiteWalk

/-! `graph::site_walk` of `engine/src/core/eval/query/graph.rs` on a builder that stands for a trie:
the builder then spells the keys of the trie and exactly the keys that the walk to the targets
spells (`WalkSpells`), or the walk stops for the indices (`site_walk_lang`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph
open plan.occurrences.Direct.Insts

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec
  Lemma.Link.QueryTable Lemma.Link.RoomUnit Lemma.Link.QueryWorld

/-- The targets of a site walk: one mark per definition, set exactly for those of `T`. -/
def TargetsRep (c : Ctx) (v : alloc.vec.Vec Bool) (T : Nat → Prop) : Prop :=
  v.val.length = c.prog.definitions.length ∧ ∀ d bb, v.val[d]? = some bb → (bb = true ↔ T d)

/-- The members of the keys at which a site walk ends: all, or those with a fallback. -/
def endsSel (c : Ctx) : eval.query.graph.Ends → Nat → Nat → Prop
  | .All => fun _ _ => True
  | .Fallback => HasFallback c.prog

theorem endsSel_iff (c : Ctx) (ends : eval.query.graph.Ends) (d l : Nat) :
    endsSel c ends d l ↔ (ends = .All ∨ HasFallback c.prog d l) := by
  cases ends <;> simp [endsSel]

/-! ## The edges and the marks of the Rust as those of the walk -/

section Edges

variable {c : Ctx} {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))}

/-- An edge of `site_edges` is a site edge with its part. -/
theorem edgeOk_edR (hok : ∀ d v, E.val[d]? = some v → ∀ x ∈ v.val, EdgeOk c.prog c.ann d x)
    {d : Nat} {v : alloc.vec.Vec (eval.heap.Seg × Usize)} (hv : E.val[d]? = some v)
    {x : eval.heap.Seg × Usize} (hx : x ∈ v.val) : ∃ s, EdR E d s x.2.val := by
  rcases hok d v hv x hx with ⟨nm, h1, -⟩ | ⟨lab, D, m, h1, -⟩
  · exact ⟨.application nm.val, v, hv, x, hx, rfl, Or.inl ⟨nm, h1, rfl⟩⟩
  · exact ⟨.label lab.val, v, hv, x, hx, rfl, Or.inr ⟨lab, h1, rfl⟩⟩

/-- **The edges of the Rust are the site edges.** -/
theorem edR_iff (hok : ∀ d v, E.val[d]? = some v → ∀ x ∈ v.val, EdgeOk c.prog c.ann d x)
    (happ : ∀ d n l f args, (Evidence.ofPlan c.prog c.ann).application d n =
      some (l, .apply f n args) → ∃ v, E.val[d]? = some v ∧ ∃ x ∈ v.val,
        (∃ nm : Usize, x.1 = .Application nm ∧ nm.val = n) ∧ x.2.val = f)
    (hlab : ∀ (d : Nat) (D : Definition) (l : Nat) (m : MemberDecl) (f : Nat),
      c.prog.definitions[d]? = some D → D.member l = some m → m.expr.IsGiven →
      (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) →
      ∃ v, E.val[d]? = some v ∧ ∃ x ∈ v.val, (∃ lab : Usize, x.1 = .Label lab ∧
        lab.val = l) ∧ x.2.val = f)
    (d : Nat) (s : Segment) (f : Nat) : EdR E d s f ↔ SiteEdge c d s f := by
  constructor
  · rintro ⟨v, hv, x, hx, rfl, ⟨nm, h1, rfl⟩ | ⟨lab, h1, rfl⟩⟩
    · rcases hok d v hv x hx with ⟨nm', h2, l, args, h3⟩ | ⟨lab, D, m, h2, -⟩
      · rw [h1] at h2
        cases h2
        exact Or.inl ⟨nm.val, l, args, rfl, h3⟩
      · rw [h1] at h2
        cases h2
    · rcases hok d v hv x hx with ⟨nm', h2, -⟩ | ⟨lab', D, m, h2, hD, hm, hg, ht⟩
      · rw [h1] at h2
        cases h2
      · rw [h1] at h2
        cases h2
        exact Or.inr ⟨lab.val, D, m, rfl, hD, hm, hg, ht⟩
  · rintro (⟨n, l, args, rfl, h⟩ | ⟨l, D, m, rfl, hD, hm, hg, ht⟩)
    · obtain ⟨v, hv, x, hx, ⟨nm, h1, h2⟩, h3⟩ := happ d n l f args h
      exact ⟨v, hv, x, hx, h3, Or.inl ⟨nm, h1, by rw [h2]⟩⟩
    · obtain ⟨v, hv, x, hx, ⟨lab, h1, h2⟩, h3⟩ := hlab d D l m f hD hm hg ht
      exact ⟨v, hv, x, hx, h3, Or.inr ⟨lab, h1, by rw [h2]⟩⟩

variable {targets : alloc.vec.Vec Bool} {T : Nat → Prop}

/-- A definition marked by `leads_to` leads to the targets. -/
theorem leadsE_leads (hTR : TargetsRep c targets T)
    (hEd : ∀ d s f, EdR E d s f → SiteEdge c d s f)
    (hok : ∀ d v, E.val[d]? = some v → ∀ x ∈ v.val, EdgeOk c.prog c.ann d x) {f : Nat}
    (h : LeadsE E.val (fun j => targets.val[j]? = some true) f) : Leads c T f := by
  induction h with
  | here h => exact .here ((hTR.2 _ true h).mp rfl)
  | edge he _ ih =>
    obtain ⟨v, hv, x, hx, rfl⟩ := he
    obtain ⟨s, hs⟩ := edgeOk_edR hok hv hx
    exact .edge (hEd _ _ _ hs) ih

/-- A definition of the program that leads to the targets is marked by `leads_to`. -/
theorem leads_leadsE (hTR : TargetsRep c targets T)
    (hed : ∀ d s f, SiteEdge c d s f → EdR E d s f)
    (hlt : ∀ d s f, SiteEdge c d s f → f < c.prog.definitions.length) {f : Nat}
    (h : Leads c T f) (hf : f < c.prog.definitions.length) :
    LeadsE E.val (fun j => targets.val[j]? = some true) f := by
  induction h with
  | @here d h =>
    obtain ⟨bb, hbb⟩ : ∃ bb, targets.val[d]? = some bb :=
      ⟨_, List.getElem?_eq_getElem (by rw [hTR.1]; exact hf)⟩
    have : bb = true := (hTR.2 d bb hbb).mpr h
    subst this
    exact .here hbb
  | @edge d g s he _ ih =>
    obtain ⟨v, hv, x, hx, hxg, -⟩ := hed _ _ _ he
    exact .edge ⟨v, hv, x, hx, hxg⟩ (ih (hlt _ _ _ he))

/-- A definition of the program that leads to the targets reaches a target of the program. -/
theorem leads_target (hlt : ∀ d s f, SiteEdge c d s f → f < c.prog.definitions.length)
    {f : Nat} (h : Leads c T f) (hf : f < c.prog.definitions.length) :
    ∃ g, g < c.prog.definitions.length ∧ T g := by
  induction h with
  | here h => exact ⟨_, hf, h⟩
  | edge he _ ih => exact ih (hlt _ _ _ he)

end Edges

/-- Every definition the walk reaches comes from the root, which leads to the targets. -/
theorem walkTo_root {c : Ctx} {U : Nat → Prop} {q : Key} {d : Nat} (h : WalkTo c U q d) :
    Leads c U c.prog.root := by
  induction h with
  | root h => exact h
  | app _ _ _ ih => exact ih
  | row _ _ _ _ ih => exact ih

/-! ## The keys of the builder -/

/-- The ids of a set of ids are below a bound when its items are. -/
theorem ids_lt {s : eval.query.table.IdSet} {xs : List Nat} (h : IdSetRep s xs) {n : Nat}
    (hx : ∀ x ∈ xs, x < n) : ∀ x ∈ s.items.val, x.val < n := by
  intro x hx'
  exact hx _ (by rw [← h.1]; exact List.mem_map_of_mem hx')

/-- **A builder of a trie without the walk**: what `site_walk` gives when it walks nothing. -/
theorem trie_ok {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {b : eval.query.graph.GraphBuilder} {m : List (Usize × Usize)} {cnt : Nat}
    (hb : TrieRep heap b m cnt)
    (hroom : heap.cells.val.length ≤ heapRoom ∧ cnt ≤ Usize.max / 2) {W : Key → Prop}
    (hW : ∀ k, ¬ W k) :
    GraphTables b ∧ 0 < b.nodes.val ∧ b.nodes.val + b.edges.val.length + 2 ≤ Usize.max ∧
      (∀ x ∈ b.ends.items.val, x.val < b.nodes.val) ∧
      ∀ k, (builderGraph b).Spells k ↔ EndLang heap b m k ∨ W k := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  have hml := hb.length_le
  have hn := hb.nodes_le
  have he := hb.edges_le
  refine ⟨hb.tables, hb.start, by split at hn <;> omega, ?_, fun k => ?_⟩
  · have := hb.last
    cases hl : b.last with
    | none =>
      rw [hl] at this
      exact ids_lt this.1 (by simp)
    | some n =>
      rw [hl] at this
      exact ids_lt this.2.1 (by simpa using this.1)
  · rw [hb.spells_iff hw k]
    exact ⟨Or.inl, fun h => h.resolve_right (hW k)⟩

section Final

variable {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {L : alloc.vec.Vec Bool}
  {ends : eval.query.graph.Ends} {r : Nat} {sel : Nat → Nat → Prop}

/-- **The keys after the walk**: those of the trie and those the walk spells. -/
theorem final_lang {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {b : eval.query.graph.GraphBuilder} {m : List (Usize × Usize)} {cnt : Nat}
    (hb : TrieRep heap b m cnt) {c : Ctx} {T : Nat → Prop} {w : eval.query.graph.SiteWalk}
    {b' : eval.query.graph.GraphBuilder} (h : WInv E L ends r sel b w b')
    (hroot : r = c.prog.root) (hlr : LdR L r) (hed1 : ∀ d s f, EdR E d s f → SiteEdge c d s f)
    (hld : ∀ f, LdR L f → Leads c T f)
    (hld_edge : ∀ d s f, SiteEdge c d s f → Leads c T f → LdR L f)
    (hed : ∀ d s f, SiteEdge c d s f → EdR E d s f)
    (hdone : ∀ d x, NodeOf r (AtR w.at) d x → DoneE sel (EdR E) (LdR L) (AtR w.at)
      (AfR w.after) (EnR b') (· ∈ (builderGraph b').edges) d x)
    (k : Key) : (builderGraph b').Spells k ↔ EndLang heap b m k ∨ WalkSpells c T sel k := by
  have h0 := hb.start
  have hEn : ∀ y, EnR b' y → (∃ n, b.last = some n ∧ n.val = y) ∨
      (b.last = none ∧ b.nodes.val ≤ y) := by
    rintro y ⟨n, hn, rfl⟩
    rcases h.last with hl | ⟨hl, n', hn', hle⟩
    · exact Or.inl ⟨n, by rw [← hl]; exact hn, rfl⟩
    · rw [hn] at hn'
      cases hn'
      exact Or.inr ⟨hl, hle⟩
  have hlast_keep : ∀ n, b.last = some n → b'.last = some n := by
    intro n hn
    rcases h.last with h1 | ⟨h1, -⟩
    · rw [h1, hn]
    · rw [hn] at h1
      cases h1
  have hEnH : ∀ y, EnR b' y → ¬ Holds m y := by
    rintro y hy ⟨q, hq, hqy⟩
    rcases hEn y hy with ⟨n, hn, rfl⟩ | ⟨-, hle⟩
    · have := hb.last
      rw [hn] at this
      obtain ⟨-, -, -, hne, -⟩ := this
      exact hne q hq (UScalar.eq_of_val_eq hqy)
    · have := (hb.held q hq).2
      omega
  have hEn0 : ¬ EnR b' 0 := fun hy => by
    rcases hEn 0 hy with ⟨n, hn, hn0⟩ | ⟨-, hle⟩
    · have := hb.last
      rw [hn] at this
      obtain ⟨-, -, h00, hne, -⟩ := this
      exact hne _ h00 (UScalar.eq_of_val_eq (by simp [hn0]))
    · omega
  have hshape : WShape c T (EdR E) (LdR L) r (AtR w.at) (AfR w.after) (EnR b') :=
    { root := hroot
      lead_root := hlr
      ed := hed1
      ld := hld
      ld_edge := hld_edge
      at0 := fun d ha => by have := (h.at_lt d 0 ha).1; omega
      at_fun := h.at_fun
      af_fun := h.af_fun
      at_af := h.at_af
      af0 := fun x l ha => by have := (h.af_lt x l 0 ha).1; omega
      en_at := h.en_at
      en_af := h.en_af
      en0 := hEn0 }
  have hends : ∀ z, z ∈ (builderGraph b').ends ↔ EnR b' z := by
    intro z
    have := h.ends_rep
    unfold EndsRep at this
    simp only [builderGraph]
    cases hl : b'.last with
    | none =>
      rw [hl] at this
      rw [this.1]
      simp [EnR, hl]
    | some n =>
      rw [hl] at this
      rw [this.2.1]
      simp [EnR, hl, eq_comm]
  have hends0 : ∀ z, z ∈ (builderGraph b).ends ↔ ∃ n, b.last = some n ∧ n.val = z := by
    intro z
    have := hb.last
    simp only [builderGraph]
    cases hl : b.last with
    | none =>
      rw [hl] at this
      rw [this.1.1]
      simp
    | some n =>
      rw [hl] at this
      rw [this.2.1.1]
      simp [eq_comm]
  let Wn : Nat → Prop := fun y => (∃ d, AtR w.at d y) ∨ ∃ x l, AfR w.after x l y
  have hWlt : ∀ y, Wn y → b.nodes.val ≤ y := by
    rintro y (⟨d, hd⟩ | ⟨x, l, ha⟩)
    · exact (h.at_lt _ _ hd).1
    · exact (h.af_lt _ _ _ ha).1
  have h0tgt : ∀ e ∈ (builderGraph b).edges, Holds m e.2.2 ∨ EnR b' e.2.2 := by
    intro e he
    have := hb.last
    cases hl : b.last with
    | none =>
      rw [hl] at this
      exact Or.inl (this.2 e he)
    | some n =>
      rw [hl] at this
      rcases this.2.2.2.2 e he with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨n, hlast_keep n hl, h1.symm⟩
  have hWsrc : ∀ e, WEdge sel (EdR E) (LdR L) r (AtR w.at) (AfR w.after) (EnR b') e →
      e.1 = 0 ∨ Wn e.1 := by
    rintro ⟨x, p, y⟩ (⟨d, hd, -⟩ | ⟨x0, l, d, f, ha, -⟩)
    · rcases hd with ⟨-, rfl⟩ | hd
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨d, hd⟩)
    · exact Or.inr (Or.inr ⟨x0, l, ha⟩)
  have hWtgt : ∀ e, WEdge sel (EdR E) (LdR L) r (AtR w.at) (AfR w.after) (EnR b') e →
      Wn e.2.2 ∨ EnR b' e.2.2 := by
    rintro ⟨x, p, y⟩ (⟨d, -, ⟨n, f, -, -, -, hA⟩ | ⟨l, f, -, -, -, ⟨-, hy⟩ | hy⟩⟩ |
      ⟨x0, l, d, f, -, -, -, -, -, hA⟩)
    · exact Or.inl (Or.inl ⟨f, hA⟩)
    · exact Or.inr hy
    · exact Or.inl (Or.inr ⟨x, l, hy⟩)
    · exact Or.inl (Or.inl ⟨f, hA⟩)
  have hWH : ∀ y, Wn y → ¬ Holds m y := by
    rintro y hy ⟨q, hq, rfl⟩
    have := hWlt _ hy
    have := (hb.held q hq).2
    omega
  have hEnW : ∀ y, EnR b' y → ¬ Wn y := by
    rintro y hy (⟨d, hd⟩ | ⟨x, l, ha⟩)
    · exact h.en_at d y hy hd
    · exact h.en_af x l y hy ha
  have hW0 : ¬ Wn 0 := fun hy => by have := hWlt 0 hy; omega
  rw [spells_iff_walk]
  constructor
  · rintro ⟨z, hwk, hz⟩
    have hz' := (hends z).mp hz
    rcases walk_split (g0 := builderGraph b) (H := Holds m) (Wn := Wn) h.sound hb.from_held h0tgt
      hb.into_start hWsrc hWtgt hWH hEnH hEnW hW0 hwk with ⟨hw0, -⟩ | ⟨hww, -⟩
    · left
      rcases hEn z hz' with ⟨n, hn, rfl⟩ | ⟨hl, hle⟩
      · exact (hb.spells_iff hw k).mp ((spells_iff_walk k).mpr
          ⟨n.val, hw0, (hends0 _).mpr ⟨n, hn, rfl⟩⟩)
      · exfalso
        cases hw0 with
        | nil => omega
        | snoc _ he _ =>
          have := hb.last
          rw [hl] at this
          obtain ⟨q, hq, hqz⟩ := this.2 _ he
          have := (hb.held q hq).2
          simp only at hqz
          omega
    · exact Or.inr ((walk_spells_iff hshape hed hdone k).mp ⟨z, hww, hz'⟩)
  · rintro (hk | hk)
    · obtain ⟨z, hwk, hz⟩ := (spells_iff_walk k).mp ((hb.spells_iff hw k).mpr hk)
      obtain ⟨n, hn, rfl⟩ := (hends0 z).mp hz
      exact ⟨n.val, walk_mono h.mono hwk, (hends _).mpr ⟨n, hlast_keep n hn, rfl⟩⟩
    · obtain ⟨z, hww, hz⟩ := (walk_spells_iff hshape hed hdone k).mpr hk
      exact ⟨z, wwalk_walk (fun e he => he) hww, (hends z).mpr hz⟩

end Final

/-! ## `site_walk` -/

/-- What the site walk on a builder of a trie asks for: the sizes of the tables that it reads, and an eighth of
the most nodes, edges or parts of the builder after it, since each of these may take an eighth of the indices.
Each definition is walked once, and each of its site edges gives at most 3 of each. -/
def walkSize (ctx : eval.context.Ctx) (cells cnt : Nat) : Nat :=
  ctx.program.definitions.val.length + ((cells + cnt + 2) +
    3 * (ctx.tables.members.entries.val.length + ctx.tables.application_of.entries.val.length) *
      (ctx.program.definitions.val.length + 1)) / 8 + 1 +
    (ctx.tables.members.entries.val.length + ctx.tables.application_of.entries.val.length)

theorem site_initial {ctx : eval.context.Ctx} {c : Ctx} {heap : eval.heap.Heap}
    {b : eval.query.graph.GraphBuilder} {m : List (Usize × Usize)} {cnt : Nat}
    (hb : TrieRep heap b m cnt)
    (Ew : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (lv : alloc.vec.Vec Bool)
    (ends : eval.query.graph.Ends) {kt : eval.table.KeyTable}
    (hkte : kt.entries.val = []) (hktw : WfKeyTable kt)
    {st : alloc.vec.Vec (Usize × Usize)} (hstl : st.val = [(ctx.program.root, 0#usize)]) :
    WInv Ew lv ends ctx.program.root.val (endsSel c ends) b
                { edges := Ew, leads := lv, ends := ends, «at» := kt, after := kt, stack := st } b ∧
    Cover Ew lv (endsSel c ends) ctx.program.root.val
                { edges := Ew, leads := lv, ends := ends, «at» := kt, after := kt, stack := st } b := by
  have hkget : ∀ a c' e, keyGet kt a c' e = none := fun a c' e => by
    simp [keyGet_eq, hkte]
  constructor
  · exact
      { edges := rfl
        leads := rfl
        ends := rfl
        tables := hb.tables
        wf_at := hktw
        wf_af := hktw
        count := by show b.nodes.val + kt.entries.val.length + kt.entries.val.length ≤ _
                    rw [hkte]; simp
        at_key := fun a c' e hne => absurd (hkget a c' e) hne
        at_lt := fun d y hy => by unfold AtR at hy; rw [hkget] at hy; cases hy
        af_lt := fun x l a hy => by unfold AfR at hy; rw [hkget] at hy; cases hy
        at_fun := fun d d' y hy => by unfold AtR at hy; rw [hkget] at hy; cases hy
        af_fun := fun x x' l l' a hy => by unfold AfR at hy; rw [hkget] at hy; cases hy
        at_af := fun d x l y hy => by unfold AtR at hy; rw [hkget] at hy; cases hy
        last := Or.inl rfl
        ends_rep := by
          have := hb.last
          unfold EndsRep
          cases hl : b.last with
          | none => rw [hl] at this; exact this.1
          | some n => rw [hl] at this; exact ⟨this.1, this.2.1⟩
        en_at := fun d y _ hy => by unfold AtR at hy; rw [hkget] at hy; cases hy
        en_af := fun x l y _ hy => by unfold AfR at hy; rw [hkget] at hy; cases hy
        mono := fun e he => he
        sound := fun e he => Or.inl he
        stack_node := fun p hp => by
          show NodeOf _ _ p.1.val p.2.val
          rw [hstl] at hp
          simp only [List.mem_singleton] at hp
          subst hp
          exact Or.inl ⟨rfl, rfl⟩
        stack_len := by show st.val.length ≤ 1 + kt.entries.val.length; rw [hstl]; simp }
  ·
    rintro d x (⟨rfl, rfl⟩ | hA)
    · exact Or.inl ⟨(ctx.program.root, 0#usize), by show _ ∈ st.val; rw [hstl]; simp,
        rfl, rfl⟩
    · unfold AtR at hA
      rw [hkget] at hA
      cases hA

/-- The scan adds at most three nodes, edges and patterns per site edge
of each visited definition. All successful paths share one terminal. -/
def WalkSpace (ctx : eval.context.Ctx) (b out : eval.query.graph.GraphBuilder) : Prop :=
  max out.nodes.val (max out.edges.val.length out.pats.val.length) ≤
    max b.nodes.val (max b.edges.val.length b.pats.val.length) +
      3 * (ctx.tables.members.entries.val.length + ctx.tables.application_of.entries.val.length) *
        (ctx.program.definitions.val.length + 1) ∧ out.ends.items.val.length ≤ 1

theorem EndsRep.length {b : eval.query.graph.GraphBuilder} (rep : EndsRep b) :
    b.ends.items.val.length ≤ 1 := by
  unfold EndsRep at rep
  cases eq : b.last <;> rw [eq] at rep
  · have len := congrArg List.length rep.1; simp at len; simp [len]
  · have len := congrArg List.length rep.2.1; simp at len; simp [len]

/-- **`site_walk`** from the start of a builder of a trie: the builder then spells the keys of the
trie and those of the walk to the targets, or the walk stops for the indices. -/
theorem try_site_walk_lang {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} (hw : WfHeap nodes heap) (hctx : CtxRep ctx heap c)
    (hwc : WfCtx ctx heap) (hS : Setup c c.ann) {b : eval.query.graph.GraphBuilder}
    {m : List (Usize × Usize)} {cnt : Nat} (hb : TrieRep heap b m cnt)
    {targets : alloc.vec.Vec Bool} {T : Nat → Prop} (hT : TargetsRep c targets T)
    (ends : eval.query.graph.Ends)
    (hroom : heap.cells.val.length ≤ heapRoom ∧ cnt ≤ Usize.max / 2) :
    eval.query.graph.try_site_walk Lemma_irEvalQueryGraphEdgeBuffer
      (Lemma_irPlanTypingSlot _) Lemma_irEvalQueryGraphSiteEdges ctx b 0#usize targets ends () ⦃ r => match r.1 with
      | .Ok _ => WalkSpace ctx b r.2.1 ∧ GraphTables r.2.1 ∧ 0 < r.2.1.nodes.val ∧
          r.2.1.nodes.val + r.2.1.edges.val.length + 2 ≤ Usize.max ∧
          (∀ x ∈ r.2.1.ends.items.val, x.val < r.2.1.nodes.val) ∧
          ∀ k, (builderGraph r.2.1).Spells k ↔ EndLang heap b m k ∨
            WalkSpells c T (endsSel c ends) k
      | .Err s => s = .Index ∧
          stepRoom < walkSize ctx heap.cells.val.length cnt ⦄ := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  have hp : ProgramRep ctx.program c.prog := hctx.1
  have hTb : TablesRep ctx.program ctx.annotations ctx.tables := hwc.2.2.2.2
  have hA : AppAgree ctx c.prog c.ann := appAgree_of ctx hp hwc.1.1 hTb
  have hAc := hS.planned.toAccepted
  have hrootv : ctx.program.root.val = c.prog.root := hp.2.2.1
  have hrootl : c.prog.root < c.prog.definitions.length := hS.planned.htyped.1
  have hlt : ∀ d s f, SiteEdge c d s f → f < c.prog.definitions.length := by
    intro d s f h
    rcases h with ⟨n, l, args, -, h⟩ | ⟨l, D, mm, -, hD, hm, hg, ht⟩
    · exact siteEdge_lt hAc.hshaped hAc.hscope hAc.htyped (Or.inl ⟨n, l, args, h⟩)
    · exact siteEdge_lt hAc.hshaped hAc.hscope hAc.htyped (Or.inr ⟨D, l, mm, hD, hm, hg, ht⟩)
  have hnoWalk : (∀ g, g < c.prog.definitions.length → ¬ T g) →
      ∀ k, ¬ WalkSpells c T (endsSel c ends) k := by
    rintro hno k ⟨q, d, l, f, -, he, hf, -, -⟩
    obtain ⟨g, hg, hTg⟩ := leads_target hlt hf (hlt _ _ _ he)
    exact hno g hg hTg
  have htrie := trie_ok hw hb hroom (W := fun _ => False) (fun _ h => h)
  have noGrowth : WalkSpace ctx b b := by
    refine ⟨Nat.le_add_right _ _, EndsRep.length ?_⟩
    have := hb.last
    unfold EndsRep
    cases hl : b.last with
    | none => rw [hl] at this; exact this.1
    | some n => rw [hl] at this; exact ⟨this.1, this.2.1⟩
  unfold eval.query.graph.try_site_walk
  refine spec_bind (any_target_spec _) ?_
  intro b1 hb1
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨noGrowth,trie_ok hw hb hroom (hnoWalk fun g hg hTg => ?_)⟩
    obtain ⟨bb, hbb⟩ : ∃ bb, targets.val[g]? = some bb :=
      ⟨_, List.getElem?_eq_getElem (by rw [hT.1]; exact hg)⟩
    have : bb = true := (hT.2 g bb hbb).mpr hTg
    subst this
    have := hb1.mpr (by rw [Proofs.deref_val]; exact List.mem_of_getElem? hbb)
    cases this
  | true =>
    simp only [↓reduceIte]
    refine spec_bind (Machine.step_room_spec _) ?_
    rintro (u1 | s1) hr1
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      refine spec_bind (Machine.step_room_spec _) ?_
      rintro (u2 | s2) hr2
      · simp only [bind_ok]
        refine spec_bind (Machine.step_room_spec _) ?_
        rintro (u3 | s3) hr3
        · simp only [bind_ok]
          simp only at hr1 hr2 hr3
          rw [alloc.vec.Vec.len_val] at hr1 hr2 hr3
          simp only [alloc.vec.Vec.length] at hr1 hr2 hr3
          have hmem := memBefore_le_members hp hTb
            (fun d D hD => (hS.planned.htyped.2.2 d D hD).1.1)
          obtain ⟨Ew, hE1, hel, hok, hall, -, hcnt2, happ, hlab⟩ := spec_imp_exists
            (QueryGraphKnown.site_edges_seg_spec ctx c.prog c.ann hTb hp hA (by omega))
          simp only [Lemma_irEvalQueryGraphSiteEdges.adjacency,
            hE1, bind_ok, uncurry]
          have hEl : ∀ (d : Nat) v, (alloc.vec.Vec.deref Ew).val[d]? = some v →
              ∀ x ∈ v.val, x.2.val < (alloc.vec.Vec.deref Ew).val.length := by
            intro d v hv x hx
            rw [Proofs.deref_val] at hv ⊢
            rw [hel]
            exact siteEdge_lt hAc.hshaped hAc.hscope hAc.htyped (edgeOk_siteEdge (hok d v hv x hx))
          obtain ⟨lv, hL1, hll, hleads⟩ := spec_imp_exists (leads_to_spec (alloc.vec.Vec.deref Ew)
            targets (by rw [Proofs.deref_val, hel]; exact hT.1) hEl)
          rw [hL1, bind_ok]
          simp only [Proofs.deref_val] at hll hleads
          obtain ⟨br, hbr⟩ : ∃ br, lv.val[ctx.program.root.val]? = some br :=
            ⟨_, List.getElem?_eq_getElem (by rw [hll, hel, hrootv]; exact hrootl)⟩
          rw [vec_index_ok hbr, bind_ok]
          have hed1 : ∀ d s f, EdR Ew d s f → SiteEdge c d s f :=
            fun d s f => (edR_iff hok happ hlab d s f).mp
          have hed : ∀ d s f, SiteEdge c d s f → EdR Ew d s f :=
            fun d s f => (edR_iff hok happ hlab d s f).mpr
          have hld : ∀ f, LdR lv f → Leads c T f := fun f hf =>
            leadsE_leads hT hed1 hok ((hleads f true hf).mp rfl)
          have hld_edge : ∀ d s f, SiteEdge c d s f → Leads c T f → LdR lv f := by
            intro d s f he hf
            have hfl := hlt _ _ _ he
            obtain ⟨bb, hbb⟩ : ∃ bb, lv.val[f]? = some bb :=
              ⟨_, List.getElem?_eq_getElem (by rw [hll, hel]; exact hfl)⟩
            have : bb = true := (hleads f bb hbb).mpr (leads_leadsE hT hed hlt hf hfl)
            subst this
            exact hbb
          cases br with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
            refine ⟨noGrowth,trie_ok hw hb hroom (fun k hk => ?_)⟩
            obtain ⟨q, d, l, f, hq, -⟩ := hk
            have hL := leads_leadsE hT hed hlt (walkTo_root hq) hrootl
            rw [hrootv] at hbr
            have := (hleads _ false hbr).mpr hL
            cases this
          | true =>
            simp only [↓reduceIte]
            obtain ⟨st, hst, hstv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
              (alloc.vec.Vec.new (Usize × Usize)) (ctx.program.root, 0#usize) (by simp; scalar_tac))
            obtain ⟨kt, hkt, hkte, hktw⟩ := spec_imp_exists new_spec
            simp only [Lemma_irEvalQueryGraphEdgeBuffer, Lemma_irEvalTableIndexBuffer,
              Lemma_irPlanTypingSlot, Lemma_irEvalTableIndexBuffer.index,
              Lemma_irPlanTypingSlot.store, hkt, hst, bind_ok, uncurry]
            have hE : ∀ v ∈ Ew.val, v.val.length ≤ ctx.tables.members.entries.val.length +
                  ctx.tables.application_of.entries.val.length ∧
                ∀ e ∈ v.val, e.2.val < Ew.val.length ∧ ∀ k, e.1 ≠ .Position k := by
              intro v hv
              obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp hv
              refine ⟨?_, fun e he => ⟨?_, fun k hk => ?_⟩⟩
              · have : v.val.length ≤ edgeCount Ew.val := by
                  unfold edgeCount
                  exact List.le_sum_of_mem (List.mem_map.mpr ⟨v, hv, rfl⟩)
                omega
              · have := hEl d v (by rw [Proofs.deref_val]; exact hd) e he
                simpa using this
              · rcases hok d v hd e he with ⟨nm, h1, -⟩ | ⟨lab, D, mm, h1, -⟩ <;>
                  rw [h1] at hk <;> cases hk
            have hstl : st.val = [(ctx.program.root, 0#usize)] := by rw [hstv]; simp
            obtain ⟨hW0,hcov⟩ := site_initial (ctx := ctx) (c := c) hb Ew lv ends hkte hktw hstl
            refine spec_bind (run_spec hp hTb (endsSel_iff c ends) (by omega) hE (by rw [hll]) hb.start
              (by rw [hel, hrootv]; exact hrootl) hW0 hcov) ?_
            rintro ⟨r3, w3, b3, ⟨⟩⟩ hq
            simp only [uncurry, spec_ok]
            cases r3 with
            | Err s =>
              refine ⟨hq.1, ?_⟩
              have h1 := hq.2
              have h2 := hb.nodes_le
              have h3 := hb.edges_le
              have h4 := hb.pats_le
              have h5 := hb.length_le
              have h6 : b.nodes.val ≤ m.length + 2 := by split at h2 <;> omega
              rw [hel] at h1
              have h7 : ctx.program.definitions.val.length = c.prog.definitions.length := hp.1.length_eq
              unfold walkSize
              rw [h7]
              omega
            | Ok u =>
              dsimp only at hq
              obtain ⟨hI3, hnil, hcov3, hbd, paid⟩ := hq
              have size := paid.max_le hW0.stack_len hI3.at_le
              rw [hel, ← hp.1.length_eq] at size
              have hdone : ∀ d x, NodeOf ctx.program.root.val (AtR w3.at) d x →
                  DoneE (endsSel c ends) (EdR Ew) (LdR lv) (AtR w3.at) (AfR w3.after) (EnR b3)
                    (· ∈ (builderGraph b3).edges) d x := fun d x hx =>
                (hcov3 d x hx).resolve_left (by rintro ⟨p, hp, -⟩; rw [hnil] at hp; cases hp)
              refine ⟨⟨size,hI3.ends_rep.length⟩,hI3.tables, by have := hI3.nodes_ge; have := hb.start; omega, ?_, ?_,
                final_lang hw hb hI3 hrootv hbr hed1 hld hld_edge hed hdone⟩
              · rcases hbd with ⟨h1, h2, -⟩ | rfl
                · omega
                · exact htrie.2.2.1
              · have := hI3.ends_rep
                unfold EndsRep at this
                cases hl : b3.last with
                | none =>
                  rw [hl] at this
                  exact ids_lt this (by simp)
                | some n =>
                  rw [hl] at this
                  exact ids_lt this.2 (by simpa using this.1)
        · simp only at hr3
          simpa [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, walkSize] using (⟨hr3.1, by
              have := hr3.2; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this; unfold walkSize; omega⟩ :
              s3 = .Index ∧ stepRoom < walkSize ctx heap.cells.val.length cnt)
      · simp only at hr2
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, walkSize] using (⟨hr2.1, by
            have := hr2.2; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this; unfold walkSize; omega⟩ :
            s2 = .Index ∧ stepRoom < walkSize ctx heap.cells.val.length cnt)
    · simp only at hr1
      simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, walkSize] using (⟨hr1.1, by
          have := hr1.2; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this; unfold walkSize; omega⟩ :
          s1 = .Index ∧ stepRoom < walkSize ctx heap.cells.val.length cnt)

theorem site_walk_lang {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} (hw : WfHeap nodes heap) (hctx : CtxRep ctx heap c)
    (hwc : WfCtx ctx heap) (hS : Setup c c.ann) {b : eval.query.graph.GraphBuilder}
    {m : List (Usize × Usize)} {cnt : Nat} (hb : TrieRep heap b m cnt)
    {targets : alloc.vec.Vec Bool} {T : Nat → Prop} (hT : TargetsRep c targets T)
    (ends : eval.query.graph.Ends)
    (hroom : heap.cells.val.length ≤ heapRoom ∧ cnt ≤ Usize.max / 2) :
    eval.query.graph.site_walk ctx b 0#usize targets ends ⦃ r => match r.1 with
      | .Ok _ => GraphTables r.2 ∧ 0 < r.2.nodes.val ∧
          r.2.nodes.val + r.2.edges.val.length + 2 ≤ Usize.max ∧
          (∀ x ∈ r.2.ends.items.val, x.val < r.2.nodes.val) ∧
          ∀ k, (builderGraph r.2).Spells k ↔ EndLang heap b m k ∨
            WalkSpells c T (endsSel c ends) k
      | .Err s => s = .Index ∧
          stepRoom < walkSize ctx heap.cells.val.length cnt ⦄ := by
  unfold eval.query.graph.site_walk
  refine spec_bind (try_site_walk_lang hw hctx hwc hS hb hT ends hroom) ?_
  rintro ⟨r, w, ⟨⟩⟩ h
  simp only [uncurry, spec_ok]
  cases r with
  | Ok _ => exact h.2
  | Err _ => exact h

end Lemma.Link.QueryGraph
