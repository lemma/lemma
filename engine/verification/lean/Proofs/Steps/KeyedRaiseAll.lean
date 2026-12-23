module
public import Proofs.Steps.KeyedRaise
public import Proofs.Steps.ListsIntern
public import Proofs.PassedList

/-! Each conflicting field or key keeps its first source ID. The subject
is shared by all sources and occurs once in the heap growth bound. -/
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir
open Classical

/-- The sources of the requirements raised in a frame. -/
def KrSources (c : Ctx) (Φ : Frame) (rs : List Requirement) : List Source :=
  rs.map fun r => ⟨c.subject Φ, r⟩

/-- The number of distinct sources of the first `j` requirements. -/
noncomputable def KrD (c : Ctx) (Φ : Frame) (rs : List Requirement) (j : Nat) : Nat :=
  (Sources.dedup (KrSources c Φ (rs.take j))).length

theorem kr_foldl_ge (acc L : List Source) : acc.length ≤ (L.foldl Sources.step acc).length := by
  induction L generalizing acc with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldl_cons]
    refine le_trans ?_ (ih _)
    unfold Sources.step
    split_ifs <;> simp

theorem kr_dedup_snoc (L : List Source) (x : Source) :
    (Sources.dedup (L ++ [x])).length =
      (Sources.dedup L).length + if x ∈ L then 0 else 1 := by
  rw [Sources.dedup_eq, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [← Sources.dedup_eq]
  unfold Sources.step
  have hm : x ∈ Sources.dedup L ↔ x ∈ L := Sources.mem_dedup
  by_cases h : x ∈ L
  · simp [hm.mpr h, h]
  · have : x ∉ Sources.dedup L := fun h' => h (hm.mp h')
    simp [this, h]

theorem kr_dedup_prefix (L M : List Source) :
    (Sources.dedup L).length ≤ (Sources.dedup (L ++ M)).length := by
  rw [Sources.dedup_eq (L ++ M), List.foldl_append, ← Sources.dedup_eq L]
  exact kr_foldl_ge _ _

theorem kr_D_le (c : Ctx) (Φ : Frame) (rs : List Requirement) (j : Nat) :
    KrD c Φ rs j ≤ KrD c Φ rs rs.length := by
  unfold KrD
  by_cases hj : j ≤ rs.length
  · have : KrSources c Φ rs = KrSources c Φ (rs.take j) ++ KrSources c Φ (rs.drop j) := by
      unfold KrSources; rw [← List.map_append, List.take_append_drop]
    rw [List.take_of_length_le (le_refl _), this]
    exact kr_dedup_prefix _ _
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (le_refl _)]

theorem kr_D_succ (c : Ctx) (Φ : Frame) (rs : List Requirement) (j : Nat) (hj : j < rs.length) :
    KrD c Φ rs (j + 1) = KrD c Φ rs j +
      if (⟨c.subject Φ, rs[j]⟩ : Source) ∈ KrSources c Φ (rs.take j) then 0 else 1 := by
  unfold KrD
  have htake : rs.take (j + 1) = rs.take j ++ [rs[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    rfl
  rw [htake]
  unfold KrSources
  rw [List.map_append]
  exact kr_dedup_snoc _ _

theorem kr_srcs_mem {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : List Usize} {ss : List Source} (h : S1Srcs nodes heap vs ss) {x : Source}
    (hx : x ∈ ss) : ∃ a ∈ vs, SourceRep nodes heap a.val x := by
  induction h with
  | nil => simp at hx
  | @cons a b _ _ hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, List.mem_cons_self, hr⟩
    · obtain ⟨a', ha', hr'⟩ := ih hx
      exact ⟨a', List.mem_cons_of_mem _ ha', hr'⟩

structure KrPrefix (nodes : List ir.program.Node) (base : eval.heap.Heap)
    (c : Ctx) (Φ : Frame) (rs : List Requirement) (owner : Usize)
    (h : eval.heap.Heap) (ids : List Usize) (i : Nat) : Prop where
  grew : Grew nodes base h (1 + KrD c Φ rs i)
  subject : SubjectRep nodes h owner.val (c.subject Φ)
  sources : S1Srcs nodes h ids (Sources.dedup (KrSources c Φ (rs.take i)))
  unique : ids.Nodup

namespace KrPrefix

variable {nodes : List ir.program.Node} {base h : eval.heap.Heap} {c : Ctx}
  {Φ : Frame} {rs : List Requirement} {owner : Usize} {ids : List Usize} {i : Nat}

theorem room (p : KrPrefix nodes base c Φ rs owner h ids i)
    (space : base.cells.val.length + 2 + KrD c Φ rs rs.length < Usize.max) :
    h.cells.val.length + 2 ≤ Usize.max := by
  have := p.grew.2.2.1
  have := kr_D_le c Φ rs i
  omega

theorem pool (p : KrPrefix nodes base c Φ rs owner h ids i) :
    ∀ x ∈ ids, S1Pool h.cells.val x := by
  intro x hx
  obtain ⟨s,hs⟩ := s1_forall₂_mem p.sources hx
  cases hs with
  | mk cell _ _ => exact ⟨_,_,cell⟩

theorem next (p : KrPrefix nodes base c Φ rs owner h ids i) (lt : i < rs.length)
    (small : CellsSmall base) (room : h.cells.val.length + 2 ≤ Usize.max)
    {req : eval.heap.Requirement} (rep : Lists.RequirementRep nodes base req rs[i])
    (size : HeapSpec.ReqSmall rs[i]) :
    ∃ rd id dst, eval.heap.req_draft req = ok rd ∧
      eval.heap.Heap.intern h (.Source owner rd) = ok (id,dst) ∧
      Grew nodes h dst 1 ∧ SourceRep nodes dst id.val ⟨c.subject Φ,rs[i]⟩ ∧
      KrPrefix nodes base c Φ rs owner dst (S1Keep ids id) (i + 1) := by
  obtain ⟨rd,id,dst,draft,call,ext,wf,bound,tiny,source,hit⟩ :=
    kr_intern_source (c := c) (Φ := Φ) p.grew.2.1 (p.grew.2.2.2 small) room p.subject
      (s1_requirementMono p.grew.1 rep) size
  refine ⟨rd,id,dst,draft,call,⟨ext,wf,bound,fun _ => tiny⟩,source,
    ⟨⟨HeapSpec.heapExtends_trans p.grew.1 ext,wf,?_,fun _ => tiny⟩,
      HeapSpec.heapExtends_subject ext p.subject,?_,s1_keep_nodup p.unique _⟩⟩
  · have := p.grew.2.2.1
    rw [kr_D_succ c Φ rs i lt]
    split_ifs with seen
    · obtain ⟨a,_,rep⟩ := kr_srcs_mem p.sources (Sources.mem_dedup.mpr seen)
      rw [hit ⟨_,rep⟩]
      omega
    · omega
  · have prior : S1Srcs nodes dst ids (Sources.dedup (KrSources c Φ (rs.take i))) :=
      p.sources.imp fun _ _ h => HeapSpec.heapExtends_source ext h
    have one : S1Srcs nodes dst [id] [⟨c.subject Φ,rs[i]⟩] := .cons source .nil
    have keep := s1_dedup_rep (s1_wf_source_inj wf) one prior
    rw [List.take_add_one,List.getElem?_eq_getElem lt]
    simp only [KrSources,List.map_append,Sources.dedup_eq,List.foldl_append]
    exact keep

theorem finish {v : alloc.vec.Vec Usize}
    (p : KrPrefix nodes base c Φ rs owner h v.val rs.length)
    (nonempty : rs ≠ []) (room : h.cells.val.length + 2 ≤ Usize.max) :
    ∃ id out, h.intern (.Violation v.deref) = ok (id,out) ∧
      Grew nodes base out (2 + KrD c Φ rs rs.length) ∧
      OptOutcomeRep nodes out (some (.Violation id)) (c.raiseAll Φ rs) := by
  have sources := p.sources
  rw [List.take_length] at sources
  have ne : Sources.dedup (KrSources c Φ rs) ≠ [] := by
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ nonempty
    have mem : (⟨c.subject Φ,r⟩ : Source) ∈ Sources.dedup (KrSources c Φ rs) :=
      Sources.mem_dedup.mpr (List.mem_map_of_mem hr)
    exact List.ne_nil_of_mem mem
  obtain ⟨id,out,call,ext,wf,bound,rep,small,-⟩ :=
    HeapSpec.intern_violation_spec h v.deref p.grew.2.1 room
      (by rw [deref_val]; exact s1_srcs_ids sources)
      (by rw [deref_val]; exact p.unique.map (fun _ _ h => UScalar.eq_of_val_eq h))
  refine ⟨id,out,call,⟨HeapSpec.heapExtends_trans p.grew.1 ext,wf,?_,fun h => small (p.grew.2.2.2 h)⟩,?_⟩
  · have := p.grew.2.2.1
    omega
  · change OptOutcomeRep nodes out _ (violationOf (Sources.dedup (KrSources c Φ rs)))
    simp only [violationOf, ne, ↓reduceDIte, OptOutcomeRep]
    exact .violation ne rep

end KrPrefix

/-- `raise` of one requirement: `GvRaise` with the growth of `Grew`. -/
def KdRaise1 : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (r : eval.heap.Requirement) (q : Requirement),
    PureEnv ctx heap c → FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    Lists.RequirementRep ctx.program.exprs.nodes.val heap r q → HeapSpec.ReqSmall q →
    ∃ o heap', eval.outcomes.raise ctx heap frame r = .ok (o, heap') ∧
      Grew ctx.program.exprs.nodes.val heap heap' 3 ∧
      OutcomeRep ctx.program.exprs.nodes.val heap' o (c.raise Φ q)

theorem kdRaise1_proof : KdRaise1 := by
  intro ctx heap c frame Φ r q hpe hΦ hreq hrs
  obtain ⟨hP, hWP, hwf, hδ, hroom, hsm, hT⟩ := hpe
  have h := s1_raise hP hT rfl hwf hWP.1 (by have := hroom.slack; omega) hsm hΦ hreq hrs
  obtain ⟨o, heap', hr, hx⟩ := s1_spec_exists_pair h
  exact ⟨o, heap', hr, ⟨hx.1, hx.2.1, hx.2.2.1, fun _ => hx.2.2.2.1⟩, hx.2.2.2.2⟩

end Lemma.Proofs
