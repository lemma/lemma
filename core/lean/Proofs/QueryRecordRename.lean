module
public import Proofs.QueryRenameRead

/-! Part B6c of proof plan q5 (design A.7, revision 3): `materialize` of `world.rs`. The record of a
place that is not canonical is the record of its canonical place, swapped back (`swap_record`, last
swap first). A renaming of the keys of two regions keeps records exact (`rep_ren`, `rep_swap`), so
the record that `materialize` gives is exact for its place (`materialize_rep`).

- `renParts`, `renRep`, `renRec`: `swap_parts`, `swap_rep`, `swap_record`. A rigid value holds no
  key and stays (`single`).
- `mayReadOwn_ren`: a read other than `openReads` of a place of the regions is of the regions, and
  read renamed (by `aStep_ren'`). `famRead_ren`: the same for chains of such reads, which reach the
  families of a record (`ARec.Rep.familiesRead`), so the families of a place of the regions are of
  the regions.
- `rep_ren`: for any renaming with `WLaws`, given that the reads and the global reads of the place
  are renamed with it; `rep_swap`: for the swap of two roots of one class (`mayRead_iff`,
  `openRead_iff`).
- `canonOf`, `materialize`, `SwapsOk`, `materialize_rep`: the swaps of a place in order (each at a
  place of its two regions: the check `all_below` of `canonicalize`), and the record of the
  canonical place swapped back, last swap first, is exact. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

/-! ## The model of `swap_record` -/

/-- `swap_parts`. -/
def renParts (fk : Key → Key) (p : AParts) : AParts :=
  ⟨p.lists.map (rV fk), p.insts.map (rI fk), p.other.map (rV fk)⟩

/-- `swap_rep`: a rigid value holds no key and stays. -/
def renRep (fk : Key → Key) : ARep → ARep
  | .top p => .top (renParts fk p)
  | .single r => .single r
  | .plain f p => .plain f (renParts fk p)

/-- `swap_record`. -/
def renRec (fk : Key → Key) (a : ARec) : ARec :=
  { rep := renRep fk a.rep
    elems := a.elems.map (rT fk)
    families := a.families.map (rP fk)
    reads := a.reads.map (rP fk)
    global := a.global }

variable {fk : Key → Key} {K : Key → Prop}

/-! ## Reads other than `openReads`, renamed -/

/-- **A read other than `openReads` of a place of the regions is of the regions, and read
renamed.** -/
theorem mayReadOwn_ren {w : World} (hW : WLaws w fk K) {π ρ : Place} (h : MayReadOwn w π ρ)
    (hπ : oP K π) : oP K ρ ∧ MayReadOwn w (rP fk π) (rP fk ρ) := by
  cases h with
  | step hA hr hρ =>
    obtain ⟨-, M', rs', -, hr', -, hown⟩ := aStep_ren' hW (aStepOwn_aStep hA) hπ hr
      (fun r hr' hp o' hm => mayOut_ren hW (hr r hr' o' hm) hp)
    obtain ⟨hA', hc⟩ := hown hA
    obtain ⟨hpρ, hm⟩ := hc _ hρ
    exact ⟨hpρ, .step hA' hr' hm⟩
  | listOf hb hc => exact ⟨hπ, .listOf hb (hW.ch _ (by exact hπ) hc)⟩
  | @body Φ e l b o₁ hb h₁ hp =>
    have hΦ : oF K Φ := hπ
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hΦ
    have hE : oF K (Φ.extend e (.pending l Φ) 0) := oF_extend K hΦ _ ((oT_pending K _ _).2 hΦ) 0
    have := MayReadOwn.body (w := w) hb h₁' ((hasPresent_rO _).2 hp)
    exact ⟨hE, by simpa using this⟩
  | @element Φ k l Ψ op e Ψ' hk ht =>
    have hΦ : oF K Φ := hπ
    have hΨ : oF K Ψ := (oT_pending K _ _).1 (oF_bound K hΦ hk)
    obtain ⟨hpe, ht'⟩ := elemFrom_ren hW ht hΨ
    exact ⟨(oT_pending K _ _).1 hpe,
      .element (op := op) (by rw [rF_bound, List.getElem?_map, hk]; rfl) ht'⟩
  | pick hx h₁ hp ht =>
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hπ
    obtain ⟨hpe, ht'⟩ := elemFrom_ren hW ht hπ
    exact ⟨(oT_pending K _ _).1 hpe, .pick hx h₁' ((hasPresent_rO _).2 hp) ht'⟩
  | keyElem hx h₁ hp ht =>
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hπ
    obtain ⟨hpe, ht'⟩ := elemFrom_ren hW ht hπ
    exact ⟨(oT_pending K _ _).1 hpe, .keyElem hx h₁' ((hasPresent_rO _).2 hp) ht'⟩
  | @keyPlace Φ x l o₁ t j ps ρ hx h₁ hp ht hj hk hρ =>
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hπ
    obtain ⟨htt, ht'⟩ := elemFrom_ren hW ht hπ
    obtain ⟨hjo, hj'⟩ := forceOut_ren hW hj htt
    have hjI : oI K j := (oV_inst K j).1 ((oO_val K).1 hjo)
    have hk' : keyPlaces w.ctx.prog (rI fk j) = some (ps.map (rP fk)) := by
      rw [keyPlaces_rI, hk]; rfl
    exact ⟨mem_keyPlaces_own hk hjI ρ hρ,
      .keyPlace hx h₁' ((hasPresent_rO _).2 hp) ht' hj' hk' (List.mem_map_of_mem hρ)⟩
  | @supplied Φ l fb D m rv f rs ρ hb hD hm hr hsh hf hu hρ =>
    have hΦ : oF K Φ := hπ
    rw [req_keyOf hW.laws hΦ l] at hr
    cases hr

/-- Chains of reads other than `openReads` from a place of the regions, renamed. -/
theorem famRead_ren {w : World} (hW : WLaws w fk K) {π σ : Place}
    (h : Relation.ReflTransGen (MayReadOwn w) π σ) (hπ : oP K π) :
    oP K σ ∧ Relation.ReflTransGen (MayReadOwn w) (rP fk π) (rP fk σ) := by
  induction h with
  | refl => exact ⟨hπ, .refl⟩
  | tail _ hr ih =>
    obtain ⟨hρ, ih'⟩ := ih
    obtain ⟨hσ, hr'⟩ := mayReadOwn_ren hW hr hρ
    exact ⟨hσ, ih'.tail hr'⟩

/-! ## Small facts -/

theorem mem_map_inv {α : Type} {f : α → α} (hf : ∀ x, f (f x) = x) {l : List α} {x : α} :
    x ∈ l.map f ↔ f x ∈ l := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    rwa [hf]
  · intro h
    exact List.mem_map.mpr ⟨f x, h, hf x⟩

theorem listLike_rV (v : Value) : (rV fk v).IsListLike ↔ v.IsListLike := by
  simp only [Value.IsListLike, asList_rV]
  constructor
  · rintro ⟨ts, h⟩
    obtain ⟨ts', h', -⟩ := Option.map_eq_some_iff.mp h
    exact ⟨ts', h'⟩
  · rintro ⟨ts, h⟩
    exact ⟨ts.map (rT fk), by rw [h]; rfl⟩

theorem rV_eq_inst (hk : ∀ k, fk (fk k) = k) {v : Value} {j : Instance} (h : rV fk v = .inst j) :
    v = .inst (rI fk j) := by
  rw [← rV_rV hk v, h, rV_inst]

theorem renRep_parts (r : ARep) : (renRep fk r).parts = renParts fk r.parts := by
  cases r <;> rfl

theorem renRep_top (r : ARep) : (∃ p, renRep fk r = .top p) ↔ ∃ p, r = .top p := by
  cases r <;> simp [renRep]

theorem renRep_single {r : ARep} {v : Value} (h : renRep fk r = .single v) : r = .single v := by
  cases r <;> simp_all [renRep]

theorem renRep_plain {r : ARep} {f : Bool} {p : AParts} (h : renRep fk r = .plain f p) :
    ∃ q, r = .plain f q ∧ p = renParts fk q := by
  cases r with
  | top q => simp [renRep] at h
  | single v => simp [renRep] at h
  | plain g q =>
    simp only [renRep, ARep.plain.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨q, rfl, rfl⟩

theorem renRep_topP {r : ARep} {p : AParts} (h : renRep fk r = .top p) :
    ∃ q, r = .top q ∧ p = renParts fk q := by
  cases r with
  | top q =>
    simp only [renRep, ARep.top.injEq] at h
    exact ⟨q, rfl, h.symm⟩
  | single v => simp [renRep] at h
  | plain g q => simp [renRep] at h

/-! ## The world at the renamed place -/

section Place

variable {w : World} (hW : WLaws w fk K) {π : Place} (hπ : oP K π)
include hW hπ

theorem mayOut_at (o : Outcome) : MayOut w (rP fk π) o ↔ MayOut w π (rO fk o) := by
  rw [mayOut_iff hW hπ (o := rO fk o), rO_rO hW.laws.inv]

theorem elemFrom_at (t : Thunk) : ElemFrom w (rP fk π) t ↔ ElemFrom w π (rT fk t) := by
  rw [elemFrom_iff hW hπ (t := rT fk t), rT_rT hW.laws.inv]

theorem readyOf_ren {t : Thunk} (h : ReadyOf w π t) : ReadyOf w (rP fk π) (rT fk t) := by
  obtain ⟨v, ts, y, hm, hv, rfl, hin⟩ := h
  exact ⟨rV fk v, ts.map (rT fk), rV fk y, by simpa using (mayOut_ren hW hm hπ).2,
    by rw [asList_rV, hv]; rfl, rfl, List.mem_map_of_mem hin⟩

theorem readyOf_at (t : Thunk) : ReadyOf w (rP fk π) t ↔ ReadyOf w π (rT fk t) := by
  constructor
  · intro h
    have := readyOf_ren hW (oP_rP hW.laws.keep hπ) h
    rwa [rP_rP hW.laws.inv] at this
  · intro h
    have := readyOf_ren hW hπ h
    rwa [rT_rT hW.laws.inv] at this

theorem openGiven_ren (h : OpenGiven w π) : OpenGiven w (rP fk π) := by
  obtain ⟨Φ, l, fb, D, m, rfl, hb, hD, hm, hs⟩ := h
  refine ⟨_, l, fb, D, m, rP_mk _ _ _, ?_, ?_, hm, hW.sup _ l hπ hs⟩
  · simp only [rF_instance, rI_argument, hb, Option.map_none]
  · simpa [rP] using hD

theorem openGiven_at : OpenGiven w (rP fk π) ↔ OpenGiven w π := by
  refine ⟨fun h => ?_, openGiven_ren hW hπ⟩
  have := openGiven_ren hW (oP_rP hW.laws.keep hπ) h
  rwa [rP_rP hW.laws.inv] at this

/-- The list values of a renamed rep at the renamed place. -/
theorem lists_at (r : ARep) (v : Value) :
    (renRep fk r).Lists w (rP fk π) v ↔ r.Lists w π (rV fk v) := by
  cases r with
  | top p =>
    simp only [renRep, ARep.Lists, listLike_rV, mayOut_at hW hπ, rO_val]
  | single _ => simp [renRep, ARep.Lists]
  | plain f p =>
    simp only [renRep, ARep.Lists, renParts]
    exact mem_map_inv (rV_rV hW.laws.inv)

end Place

/-! ## Exact records, renamed -/

/-- **A renaming of the keys of two regions keeps a record exact** for a place of the regions,
given that the reads and the global reads of the place are renamed with it. -/
theorem rep_ren {w : World} (hW : WLaws w fk K) {π : Place} (hπ : oP K π) {a : ARec}
    (h : ARec.Rep w π a)
    (hreads : ∀ ρ, MayRead' w π ρ ↔ MayRead' w (rP fk π) (rP fk ρ))
    (hopen : ∀ ρ, OpenRead w π ρ ↔ OpenRead w (rP fk π) (rP fk ρ)) :
    ARec.Rep w (rP fk π) (renRec fk a) := by
  have hk := hW.laws.inv
  have hfam : ∀ σ ∈ a.families, oP K σ := fun σ hσ => (famRead_ren hW (h.familiesRead σ hσ) hπ).1
  have hel : ∀ t ∈ a.elems, oT K t := fun t ht =>
    (elemFrom_ren hW ((h.elems t).mpr (Or.inl ht)) hπ).1
  refine
    { top := ?_, single := ?_, plain := ?_, lists := ?_, listsLike := ?_, topLists := ?_,
      insts := ?_, other := ?_, otherKind := ?_, elems := ?_, families := ?_, reads := ?_,
      global := ?_, readsOwn := ?_, readyCovered := ?_, familiesRead := ?_ }
  · show (∃ p, renRep fk a.rep = .top p) ↔ _
    rw [renRep_top, h.top, mayBePresent_iff hW hπ]
  · intro r hr
    have hr' := renRep_single hr
    obtain ⟨hrig, hout⟩ := h.single r hr'
    refine ⟨hrig, fun o => ?_⟩
    rw [mayOut_at hW hπ, hout]
    constructor
    · intro e
      have := congrArg (rO fk) e
      rwa [rO_rO hk, rO_val, rigid_rV fk hrig] at this
    · rintro rfl
      rw [rO_val, rigid_rV fk hrig]
  · intro f p hr
    obtain ⟨q, hq, -⟩ := renRep_plain hr
    obtain ⟨hrig, hf⟩ := h.plain f q hq
    refine ⟨fun v hv => ?_, ?_⟩
    · rw [mayOut_at hW hπ, rO_val, rigid_rV fk hv]
      exact hrig v hv
    · rw [← hf]
      constructor
      · rintro ⟨o, ho, hn⟩
        exact ⟨rO fk o, (mayOut_at hW hπ o).mp ho, (noValue_rO o).2 hn⟩
      · rintro ⟨o, ho, hn⟩
        refine ⟨rO fk o, (mayOut_at hW hπ _).mpr (by rwa [rO_rO hk]), (noValue_rO o).2 hn⟩
  · intro v hv
    show MayOut w (rP fk π) (.val v) ↔ (renRep fk a.rep).Lists w (rP fk π) v
    rw [mayOut_at hW hπ, rO_val, lists_at hW hπ]
    exact h.lists (rV fk v) ((listLike_rV v).2 hv)
  · intro v hv
    simp only [renRec, renRep_parts, renParts, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact (listLike_rV u).2 (h.listsLike u hu)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := renRep_topP hp
    simp [renParts, h.topLists q hq]
  · intro j
    show MayOut w (rP fk π) (.val (.inst j)) ↔ j ∈ (renRep fk a.rep).parts.insts
    rw [mayOut_at hW hπ, rO_val, rV_inst, h.insts, renRep_parts]
    exact (mem_map_inv (rI_rI hk)).symm
  · intro v hr hl hi
    show MayOut w (rP fk π) (.val v) ↔ v ∈ (renRep fk a.rep).parts.other
    rw [mayOut_at hW hπ, rO_val, renRep_parts]
    have hr' : ¬ (rV fk v).Rigid := fun h' => hr (rigid_of_rV fk h')
    have hl' : ¬ (rV fk v).IsListLike := fun h' => hl ((listLike_rV v).1 h')
    have hi' : ∀ j, rV fk v ≠ .inst j := fun j h' => hi _ (rV_eq_inst hk h')
    rw [h.other _ hr' hl' hi']
    exact (mem_map_inv (rV_rV hk)).symm
  · intro v hv
    simp only [renRec, renRep_parts, renParts, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    obtain ⟨hr, hl, hi⟩ := h.otherKind u hu
    refine ⟨fun h' => hr (rigid_of_rV fk h'), fun h' => hl ((listLike_rV u).1 h'), fun j h' => ?_⟩
    exact hi _ (by rw [← rV_rV hk u, h', rV_inst])
  · intro t
    show ElemFrom w (rP fk π) t ↔ t ∈ a.elems.map (rT fk) ∨ ∃ σ ∈ a.families.map (rP fk), _
    rw [elemFrom_at hW hπ, h.elems, mem_map_inv (rT_rT hk)]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨σ, hσ, hr⟩
      refine ⟨rP fk σ, List.mem_map_of_mem hσ, ?_⟩
      rw [readyOf_at hW (hfam σ hσ)]
      exact hr
    · rintro ⟨σ', hσ', hr⟩
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hσ'
      exact ⟨σ, hσ, (readyOf_at hW (hfam σ hσ) t).mp hr⟩
  · intro σ' hσ'
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hσ'
    exact mayBePresent_ren hW (hfam σ hσ) (h.families σ hσ)
  · intro ρ
    show MayRead' w (rP fk π) ρ ↔ ρ ∈ a.reads.map (rP fk) ∨ (a.global = true ∧ _)
    have e1 := hreads (rP fk ρ)
    have e2 := hopen (rP fk ρ)
    rw [rP_rP hk] at e1 e2
    rw [← e1, h.reads, ← e2, mem_map_inv (rP_rP hk)]
  · show a.global = true ↔ _
    rw [h.global, openGiven_at hW hπ]
  · intro ρ' hρ'
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hρ'
    exact (mayReadOwn_ren hW (h.readsOwn ρ hρ) hπ).2
  · intro x hx
    rw [elemFrom_at hW hπ, rT_ready] at hx
    rcases h.readyCovered _ hx with hr | ⟨t, ht, hf⟩
    · exact Or.inl (rigid_of_rV fk hr)
    · refine Or.inr ⟨rT fk t, List.mem_map_of_mem ht, ?_⟩
      have := (forceOut_ren hW hf (hel t ht)).2
      rwa [rO_val, rV_rV hk] at this
  · intro σ' hσ'
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hσ'
    exact (famRead_ren hW (h.familiesRead σ hσ) hπ).2

section Class

variable {w : World} {A : Annotations} {L : Limits} {R1 R2 : Key} {dd : Nat}

/-- **The swap of two roots of one class keeps a record exact** for a place of their regions:
`swap_record`. -/
theorem rep_swap (H : QueryDepthW.TS.Hyp w A L) (hW : WLaws w (swapK R1 R2) (Below R1 R2))
    (hc : OneClass w R1 R2 dd) (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    {π : Place} (hπ : oP (Below R1 R2) π) {a : ARec} (h : ARec.Rep w π a) :
    ARec.Rep w (rP (swapK R1 R2) π) (renRec (swapK R1 R2) a) :=
  rep_ren hW hπ h (mayRead_iff H hW hc hO hπ) (openRead_iff H hW hc hO hπ)

end Class

/-! ## `materialize` -/

/-- `canonicalize`: the place that a place and its swaps, in order, give. -/
noncomputable def canonOf : List (Key × Key) → Place → Place
  | [], π => π
  | s :: ss, π => canonOf ss (rP (swapK s.1 s.2) π)

/-- `materialize`: the record of the canonical place, swapped back, last swap first. -/
noncomputable def materialize : List (Key × Key) → ARec → ARec
  | [], a => a
  | s :: ss, a => renRec (swapK s.1 s.2) (materialize ss a)

/-- The swaps of a place, in order: each is of two roots of one class, at a place of their regions
(`all_below` of `canonicalize`). -/
def SwapsOk (w : World) : List (Key × Key) → Place → Prop
  | [], _ => True
  | s :: ss, π => (∃ dd, OneClass w s.1 s.2 dd) ∧ WLaws w (swapK s.1 s.2) (Below s.1 s.2) ∧
      oP (Below s.1 s.2) π ∧ SwapsOk w ss (rP (swapK s.1 s.2) π)

/-- **`materialize` gives an exact record**: the record of the canonical place of a place, exact
for it, swapped back. -/
theorem materialize_rep {w : World} {A : Annotations} {L : Limits} (H : QueryDepthW.TS.Hyp w A L)
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k) {a : ARec} :
    ∀ (ss : List (Key × Key)) (π : Place), SwapsOk w ss π → ARec.Rep w (canonOf ss π) a →
      ARec.Rep w π (materialize ss a)
  | [], π, _, h => h
  | s :: ss, π, ⟨⟨dd, hc⟩, hW, hπ, hs⟩, h => by
    have ih := materialize_rep H hO ss _ hs h
    have := rep_swap H hW hc hO (oP_rP hW.laws.keep hπ) ih
    rwa [rP_rP hW.laws.inv] at this

end Ren

end Lemma.Ir
