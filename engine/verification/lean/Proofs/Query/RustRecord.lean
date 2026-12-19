module
public import Proofs.Query.RustRep

/-! The reps and records of `engine/src/core/eval/query/table.rs`: every function of
`Rep` and `Record` returns `ok` and refines `RepRep` and `RecordRep`. `Rep::join`
is `ARep.join eqv` for an `eqv` that decides the equality of the ids of rigid values (by
hash-consing, the equality of the values: `rep_join_spec_wf`), up to the members of the lists of
the parts (`ARep.Same`); `Record::join` is the join of the reps, the unions of the lists and either
`global`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Ir

/-- The number of values of the parts of a rep. -/
def ARep.size (r : ARep) : Nat := r.parts.size

/-- The number of ids of a record: the room its sets need. Its reads are a set of the Rust (its
own reads and its ways), so their number is that of the Rust (`recSize`). -/
def ARec.size (a : ARec) : Nat :=
  a.rep.size + a.elems.length + a.families.length

/-- The join of two records of the Lean: the join of the reps, the lists of both, either global.
`Record::join`. -/
def ARec.join (eqv : Value → Value → Bool) (a b : ARec) : ARec :=
  ⟨ARep.join eqv a.rep b.rep, a.elems ++ b.elems, a.families ++ b.families, a.reads ++ b.reads,
    a.global || b.global⟩

theorem ARep.Same.refl : ∀ r : ARep, ARep.Same r r
  | .top p => AParts.Same.refl p
  | .single _ => rfl
  | .plain _ p => ⟨rfl, AParts.Same.refl p⟩

end Lemma.Ir

namespace Lemma.Link.QueryTable

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Ir

/-! ## The kinds of reps -/

theorem repRep_top {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.query.table.Parts} {A : ARep} (h : RepRep nodes heap (.Top p) A) :
    ∃ P, A = .top P ∧ PartsRep nodes heap p P := by
  cases A <;> simp only [RepRep] at h
  exact ⟨_, rfl, h⟩

theorem repRep_single {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize}
    {A : ARep} (h : RepRep nodes heap (.Single v) A) :
    ∃ R, A = .single R ∧ ValueRep nodes heap v.val R := by
  cases A <;> simp only [RepRep] at h
  exact ⟨_, rfl, h⟩

theorem repRep_plain {nodes : List ir.program.Node} {heap : eval.heap.Heap} {f : Bool}
    {p : eval.query.table.Parts} {A : ARep} (h : RepRep nodes heap (.Plain f p) A) :
    ∃ P, A = .plain f P ∧ PartsRep nodes heap p P := by
  cases A <;> simp only [RepRep] at h
  exact ⟨_, by rw [h.1], h.2⟩

/-! ## Reps -/

/-- `Rep::empty`: no outcome. -/
theorem rep_empty_spec (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.query.table.Rep.empty ⦃ r => RepRep nodes heap r ARep.empty ⦄ := by
  unfold eval.query.table.Rep.empty
  obtain ⟨p, hp, hpr⟩ := spec_imp_exists (parts_empty_spec nodes heap)
  rw [hp, bind_ok, spec_ok]
  exact ⟨rfl, hpr⟩

/-- `Rep::is_empty`: whether the rep stands for no outcome. -/
theorem rep_is_empty_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    eval.query.table.Rep.is_empty r ⦃ b => b = true ↔ ∃ P, A = .plain false P ∧ P.isEmpty ⦄ := by
  unfold eval.query.table.Rep.is_empty
  cases r with
  | Top p =>
    obtain ⟨P, rfl, -⟩ := repRep_top h
    simp
  | Single v =>
    obtain ⟨R, rfl, -⟩ := repRep_single h
    simp
  | Plain f p =>
    obtain ⟨P, rfl, hP⟩ := repRep_plain h
    cases f with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine spec_mono (parts_is_empty_spec hP) ?_
      intro b hb
      rw [hb]
      simp

/-- `Rep::is_top`: whether the place may have a `present` source. -/
theorem rep_is_top_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    eval.query.table.Rep.is_top r ⦃ b => b = true ↔ ∃ P, A = .top P ⦄ := by
  unfold eval.query.table.Rep.is_top
  cases r with
  | Top p =>
    obtain ⟨P, rfl, -⟩ := repRep_top h
    simp
  | Single v =>
    obtain ⟨R, rfl, -⟩ := repRep_single h
    simp
  | Plain f p =>
    obtain ⟨P, rfl, -⟩ := repRep_plain h
    simp

/-- `Rep::copy`: the same outcomes. -/
theorem rep_copy_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A)
    (hroom : A.size + 2 ≤ Usize.max) :
    eval.query.table.Rep.copy r ⦃ r' => RepRep nodes heap r' A ⦄ := by
  unfold eval.query.table.Rep.copy
  cases r with
  | Top p =>
    obtain ⟨P, rfl, hP⟩ := repRep_top h
    obtain ⟨p1, hp1, hp1r⟩ := spec_imp_exists (parts_copy_spec hP hroom)
    simp only
    rw [hp1, bind_ok, spec_ok]
    exact hp1r
  | Single v =>
    simp only [spec_ok]
    exact h
  | Plain f p =>
    obtain ⟨P, rfl, hP⟩ := repRep_plain h
    obtain ⟨p1, hp1, hp1r⟩ := spec_imp_exists (parts_copy_spec hP hroom)
    simp only
    rw [hp1, bind_ok, spec_ok]
    exact ⟨rfl, hp1r⟩

/-- The join of two parts at `Top`: `Top(Parts::at_top(&Parts::join(p, q)))`. -/
theorem top_join_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p q : eval.query.table.Parts} {P Q : AParts} (hp : PartsRep nodes heap p P)
    (hq : PartsRep nodes heap q Q) (hroom : P.size + Q.size + 2 ≤ Usize.max) :
    (do
      let p1 ← eval.query.table.Parts.join p q
      let p2 ← eval.query.table.Parts.at_top p1
      ok (eval.query.table.Rep.Top p2)) ⦃ r => ∃ C, RepRep nodes heap r C ∧
        ARep.Same C (.top (P.join Q).atTop) ⦄ := by
  obtain ⟨p1, hp1, C, hC, hCs, hCl⟩ := spec_imp_exists (parts_join_spec hp hq hroom)
  rw [hp1, bind_ok]
  obtain ⟨p2, hp2, hp2r⟩ := spec_imp_exists (parts_at_top_spec hC (by omega))
  rw [hp2, bind_ok, spec_ok]
  exact ⟨.top C.atTop, hp2r, hCs.atTop⟩

/-- The rep `Top(Parts::at_top(p))`. -/
theorem top_at_top_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.query.table.Parts} {P : AParts} (hp : PartsRep nodes heap p P)
    (hroom : P.size + 2 ≤ Usize.max) :
    (do
      let p1 ← eval.query.table.Parts.at_top p
      ok (eval.query.table.Rep.Top p1)) ⦃ r => ∃ C, RepRep nodes heap r C ∧
        ARep.Same C (.top P.atTop) ⦄ := by
  obtain ⟨p1, hp1, hp1r⟩ := spec_imp_exists (parts_at_top_spec hp hroom)
  rw [hp1, bind_ok, spec_ok]
  exact ⟨.top P.atTop, hp1r, ARep.Same.refl _⟩

/-- `Rep::join`: the join of the Lean, `ARep.join eqv`, for an `eqv` that decides the equality of
the ids of two rigid values, up to the members of the lists of the parts. -/
theorem rep_join_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (eqv : Value → Value → Bool)
    (heqv : ∀ (i j : Usize) (x y : Value), ValueRep nodes heap i.val x → ValueRep nodes heap j.val y →
      (eqv x y = true ↔ i = j))
    {a b : eval.query.table.Rep} {A B : ARep} (ha : RepRep nodes heap a A)
    (hb : RepRep nodes heap b B) (hroom : A.size + B.size + 2 ≤ Usize.max) :
    eval.query.table.Rep.join a b ⦃ r => ∃ C, RepRep nodes heap r C ∧
      ARep.Same C (ARep.join eqv A B) ⦄ := by
  unfold eval.query.table.Rep.join
  simp only [ARep.size] at hroom
  cases a with
  | Top p =>
    obtain ⟨P, rfl, hP⟩ := repRep_top ha
    cases b with
    | Top q =>
      obtain ⟨Q, rfl, hQ⟩ := repRep_top hb
      exact top_join_spec hP hQ hroom
    | Single s =>
      obtain ⟨S, rfl, -⟩ := repRep_single hb
      exact top_at_top_spec hP (by simp [ARep.parts, AParts.size] at hroom ⊢; omega)
    | Plain g q =>
      obtain ⟨Q, rfl, hQ⟩ := repRep_plain hb
      exact top_join_spec hP hQ hroom
  | Single r =>
    obtain ⟨R, rfl, hR⟩ := repRep_single ha
    cases b with
    | Top q =>
      obtain ⟨Q, rfl, hQ⟩ := repRep_top hb
      exact top_at_top_spec hQ (by simp [ARep.parts, AParts.size] at hroom ⊢; omega)
    | Single s =>
      obtain ⟨S, rfl, hS⟩ := repRep_single hb
      have he := heqv r s R S hR hS
      by_cases hrs : r = s
      · simp only [hrs, ↓reduceIte, spec_ok]
        refine ⟨.single R, hrs ▸ hR, ?_⟩
        simp only [ARep.join, he.mpr hrs, ↓reduceIte]
        exact rfl
      · simp only [hrs, ↓reduceIte]
        obtain ⟨p, hp, hpr⟩ := spec_imp_exists (parts_empty_spec nodes heap)
        rw [hp, bind_ok, spec_ok]
        have hne : eqv R S = false := by
          cases h : eqv R S
          · rfl
          · exact absurd (he.mp h) hrs
        refine ⟨.top AParts.empty, hpr, ?_⟩
        simp only [ARep.join, hne, Bool.false_eq_true, ↓reduceIte]
        exact AParts.Same.refl _
    | Plain f q =>
      obtain ⟨Q, rfl, hQ⟩ := repRep_plain hb
      have hroom' : Q.size + 2 ≤ Usize.max := by
        simp [ARep.parts, AParts.size] at hroom ⊢; omega
      cases f with
      | true =>
        simp only [↓reduceIte]
        refine spec_mono (top_at_top_spec hQ hroom') ?_
        rintro r' ⟨C, hC, hCs⟩
        exact ⟨C, hC, by simpa [ARep.join] using hCs⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨e, he, hev⟩ := spec_imp_exists (parts_is_empty_spec hQ)
        rw [he, bind_ok]
        cases e with
        | true =>
          simp only [↓reduceIte, spec_ok]
          refine ⟨.single R, hR, ?_⟩
          simp only [ARep.join, ← hev, Bool.not_false, Bool.and_self, ↓reduceIte]
          exact rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine spec_mono (top_at_top_spec hQ hroom') ?_
          rintro r' ⟨C, hC, hCs⟩
          refine ⟨C, hC, ?_⟩
          simpa [ARep.join, ← hev] using hCs
  | Plain f p =>
    obtain ⟨P, rfl, hP⟩ := repRep_plain ha
    cases b with
    | Top q =>
      obtain ⟨Q, rfl, hQ⟩ := repRep_top hb
      exact top_join_spec hP hQ hroom
    | Single s =>
      obtain ⟨S, rfl, hS⟩ := repRep_single hb
      have hroom' : P.size + 2 ≤ Usize.max := by
        simp [ARep.parts, AParts.size] at hroom ⊢; omega
      cases f with
      | true =>
        simp only [↓reduceIte]
        refine spec_mono (top_at_top_spec hP hroom') ?_
        rintro r' ⟨C, hC, hCs⟩
        exact ⟨C, hC, by simpa [ARep.join] using hCs⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨e, he, hev⟩ := spec_imp_exists (parts_is_empty_spec hP)
        rw [he, bind_ok]
        cases e with
        | true =>
          simp only [↓reduceIte, spec_ok]
          refine ⟨.single S, hS, ?_⟩
          simp only [ARep.join, ← hev, Bool.not_false, Bool.and_self, ↓reduceIte]
          exact rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine spec_mono (top_at_top_spec hP hroom') ?_
          rintro r' ⟨C, hC, hCs⟩
          refine ⟨C, hC, ?_⟩
          simpa [ARep.join, ← hev] using hCs
    | Plain g q =>
      obtain ⟨Q, rfl, hQ⟩ := repRep_plain hb
      have hfg : (if f = true then (ok true : Result Bool) else ok g) = ok (f || g) := by
        cases f <;> rfl
      simp only
      rw [hfg, bind_ok]
      obtain ⟨p1, hp1, C, hC, hCs, -⟩ := spec_imp_exists (parts_join_spec hP hQ hroom)
      rw [hp1, bind_ok, spec_ok]
      exact ⟨.plain (f || g) C, ⟨rfl, hC⟩, rfl, hCs⟩

/-- On a heap whose ids are one to one, `Rep::join` is the join of the Lean with the equality of
values. -/
theorem rep_join_spec_wf {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {a b : eval.query.table.Rep} {A B : ARep}
    (ha : RepRep nodes heap a A) (hb : RepRep nodes heap b B)
    (hroom : A.size + B.size + 2 ≤ Usize.max) :
    eval.query.table.Rep.join a b ⦃ r => ∃ C, RepRep nodes heap r C ∧
      ARep.Same C (ARep.join (fun x y => @decide (x = y) (Classical.propDecidable _)) A B) ⦄ := by
  refine rep_join_spec _ (fun i j x y hx hy => ?_) ha hb hroom
  simp only [decide_eq_true_eq]
  constructor
  · rintro rfl
    exact usize_ext (valueRep_inj hw _ _ _ hx hy)
  · rintro rfl
    exact valueRep_fun' _ _ _ hx hy

/-- `Rep::same` on a heap whose ids are one to one: whether the reps stand for the same outcomes. -/
theorem rep_same_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {a b : eval.query.table.Rep} {A B : ARep}
    (ha : RepRep nodes heap a A) (hb : RepRep nodes heap b B) :
    eval.query.table.Rep.same a b ⦃ r => r = true ↔ ARep.Same A B ⦄ := by
  unfold eval.query.table.Rep.same
  cases a with
  | Top p =>
    obtain ⟨P, rfl, hP⟩ := repRep_top ha
    cases b with
    | Top q =>
      obtain ⟨Q, rfl, hQ⟩ := repRep_top hb
      exact parts_same_spec hw hP hQ
    | Single s =>
      obtain ⟨S, rfl, -⟩ := repRep_single hb
      simp [ARep.Same]
    | Plain g q =>
      obtain ⟨Q, rfl, -⟩ := repRep_plain hb
      simp [ARep.Same]
  | Single r =>
    obtain ⟨R, rfl, hR⟩ := repRep_single ha
    cases b with
    | Top q =>
      obtain ⟨Q, rfl, -⟩ := repRep_top hb
      simp [ARep.Same]
    | Single s =>
      obtain ⟨S, rfl, hS⟩ := repRep_single hb
      simp only [spec_ok, decide_eq_true_eq, ARep.Same]
      constructor
      · rintro rfl
        exact valueRep_fun' _ _ _ hR hS
      · rintro rfl
        exact usize_ext (valueRep_inj hw _ _ _ hR hS)
    | Plain g q =>
      obtain ⟨Q, rfl, -⟩ := repRep_plain hb
      simp [ARep.Same]
  | Plain f p =>
    obtain ⟨P, rfl, hP⟩ := repRep_plain ha
    cases b with
    | Top q =>
      obtain ⟨Q, rfl, -⟩ := repRep_top hb
      simp [ARep.Same]
    | Single s =>
      obtain ⟨S, rfl, -⟩ := repRep_single hb
      simp [ARep.Same]
    | Plain g q =>
      obtain ⟨Q, rfl, hQ⟩ := repRep_plain hb
      by_cases hfg : f = g
      · subst hfg
        simp only [↓reduceIte]
        refine spec_mono (parts_same_spec hw hP hQ) ?_
        intro r hr
        rw [hr]
        simp [ARep.Same]
      · simp only [hfg, ↓reduceIte, spec_ok, Bool.false_eq_true, ARep.Same, false_and]

/-! ## Records -/

theorem idUnion_length_le (xs ys : List Nat) : (idUnion xs ys).length ≤ xs.length + ys.length := by
  unfold idUnion
  rw [List.length_append]
  have := List.length_filter_le (fun y => decide (y ∉ xs)) ys
  omega

/-- The number of ids of a record of the Rust that stands for `A`: the room its sets need. -/
def recSize (r : eval.query.table.Record) (A : ARec) : Nat :=
  A.size + r.reads.items.val.length + r.ways.items.val.length

/-- The places that the own reads `rs` and the ways `ys` of a record stand for. -/
def ReadsOf (ps : List Place) (ws : eval.query.ways.Ways) (rs ys : List Nat) (π : Place) : Prop :=
  ∃ i, ps[i]? = some π ∧ (i ∈ rs ∨ ∃ k ∈ ys, WayReads ws k i)

/-- `Record::empty`: no outcome, element or read. -/
theorem record_empty_spec (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (ws : eval.query.ways.Ways) :
    eval.query.table.Record.empty ⦃ r =>
      RecordRep nodes heap ps ws r ⟨ARep.empty, [], [], [], false⟩ ⦄ := by
  unfold eval.query.table.Record.empty
  obtain ⟨p, hp, hpr⟩ := spec_imp_exists (rep_empty_spec nodes heap)
  rw [hp, bind_ok]
  obtain ⟨s, hs, hsr⟩ := spec_imp_exists idSet_new_spec
  rw [hs, bind_ok, spec_ok]
  exact ⟨hpr, ⟨[], hsr, .nil⟩, ⟨[], hsr, .nil⟩, ⟨[], [], hsr, hsr, by simp, by simp⟩, rfl⟩

/-- `Record::copy`: the same record. -/
theorem record_copy_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    {ws : eval.query.ways.Ways} {r : eval.query.table.Record} {A : ARec}
    (h : RecordRep nodes heap ps ws r A) (hroom : recSize r A + 2 ≤ Usize.max) :
    eval.query.table.Record.copy r ⦃ r' => RecordRep nodes heap ps ws r' A ∧
      r'.reads.items.val.length = r.reads.items.val.length ∧
      r'.ways.items.val.map (·.val) = r.ways.items.val.map (·.val) ⦄ := by
  obtain ⟨hrep, ⟨ts, hts, htf⟩, ⟨fs, hfs, hff⟩, ⟨rs, ys, hrs, hys, hlt, hR⟩, hg⟩ := h
  have e1 := htf.length_eq
  have e2 := hff.length_eq
  have e3 : rs.length = r.reads.items.val.length := by rw [← hrs.1]; simp
  have e4 : ys.length = r.ways.items.val.length := by rw [← hys.1]; simp
  unfold recSize ARec.size at hroom
  unfold eval.query.table.Record.copy
  obtain ⟨a, ha, har⟩ := spec_imp_exists (rep_copy_spec hrep (by omega))
  rw [ha, bind_ok]
  obtain ⟨b, hb, hbr⟩ := spec_imp_exists (idSet_copy_spec hts (by omega))
  rw [hb, bind_ok]
  obtain ⟨c, hc, hcr⟩ := spec_imp_exists (idSet_copy_spec hfs (by omega))
  rw [hc, bind_ok]
  obtain ⟨d, hd, hdr⟩ := spec_imp_exists (idSet_copy_spec hrs (by omega))
  rw [hd, bind_ok]
  obtain ⟨e, he, her⟩ := spec_imp_exists (idSet_copy_spec hys (by omega))
  rw [he, bind_ok, spec_ok]
  refine ⟨⟨har, ⟨ts, hbr, htf⟩, ⟨fs, hcr, hff⟩, ⟨rs, ys, hdr, her, hlt, hR⟩, hg⟩, ?_, ?_⟩
  · rw [← e3, ← hdr.1]; simp
  · rw [her.1, hys.1]

/-- `Record::join`: the join of the records of the Lean (`ARec.join`), up to the members of the
lists. -/
theorem record_join_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    {ws : eval.query.ways.Ways} (eqv : Value → Value → Bool)
    (heqv : ∀ (i j : Usize) (x y : Value), ValueRep nodes heap i.val x → ValueRep nodes heap j.val y →
      (eqv x y = true ↔ i = j))
    {a b : eval.query.table.Record} {A B : ARec} (ha : RecordRep nodes heap ps ws a A)
    (hb : RecordRep nodes heap ps ws b B) (hroom : recSize a A + recSize b B + 2 ≤ Usize.max) :
    eval.query.table.Record.join a b ⦃ r => ∃ C, RecordRep nodes heap ps ws r C ∧
      ARec.Same C (ARec.join eqv A B) ∧
      r.reads.items.val.length ≤ a.reads.items.val.length + b.reads.items.val.length ∧
      r.ways.items.val.length ≤ a.ways.items.val.length + b.ways.items.val.length ⦄ := by
  obtain ⟨harep, ⟨ts, hts, htf⟩, ⟨fs, hfs, hff⟩, ⟨rs, ys, hrs, hys, hlt, hR⟩, hag⟩ := ha
  obtain ⟨hbrep, ⟨ts', hts', htf'⟩, ⟨fs', hfs', hff'⟩, ⟨rs', ys', hrs', hys', hlt', hR'⟩, hbg⟩ := hb
  have e1 := htf.length_eq
  have e2 := hff.length_eq
  have e1' := htf'.length_eq
  have e2' := hff'.length_eq
  have e3 : rs.length = a.reads.items.val.length := by rw [← hrs.1]; simp
  have e4 : ys.length = a.ways.items.val.length := by rw [← hys.1]; simp
  have e3' : rs'.length = b.reads.items.val.length := by rw [← hrs'.1]; simp
  have e4' : ys'.length = b.ways.items.val.length := by rw [← hys'.1]; simp
  unfold recSize ARec.size at hroom
  unfold eval.query.table.Record.join
  obtain ⟨r0, hr0, C, hC, hCs⟩ := spec_imp_exists (rep_join_spec eqv heqv harep hbrep (by omega))
  rw [hr0, bind_ok]
  obtain ⟨s1, hs1, hs1r⟩ := spec_imp_exists (idSet_union_spec hts hts' (by omega))
  rw [hs1, bind_ok]
  obtain ⟨s2, hs2, hs2r⟩ := spec_imp_exists (idSet_union_spec hfs hfs' (by omega))
  rw [hs2, bind_ok]
  obtain ⟨s3, hs3, hs3r⟩ := spec_imp_exists (idSet_union_spec hrs hrs' (by omega))
  rw [hs3, bind_ok]
  obtain ⟨s4, hs4, hs4r⟩ := spec_imp_exists (idSet_union_spec hys hys' (by omega))
  rw [hs4, bind_ok]
  obtain ⟨T, hT, hTm⟩ := forall₂_idUnion thunkRep_fun' htf htf'
  obtain ⟨F, hF, hFm⟩ := forall₂_idUnion placeAt_fun hff hff'
  have hl3 : s3.items.val.length ≤ a.reads.items.val.length + b.reads.items.val.length := by
    have h := idUnion_length_le rs rs'
    have : s3.items.val.length = (idUnion rs rs').length := by rw [← hs3r.1]; simp
    omega
  have hl4 : s4.items.val.length ≤ a.ways.items.val.length + b.ways.items.val.length := by
    have h := idUnion_length_le ys ys'
    have : s4.items.val.length = (idUnion ys ys').length := by rw [← hs4r.1]; simp
    omega
  have hreads : ∀ π, π ∈ A.reads ++ B.reads ↔ ReadsOf ps ws (idUnion rs rs') (idUnion ys ys') π := by
    intro π
    rw [List.mem_append, hR π, hR' π]
    simp only [ReadsOf, mem_idUnion]
    constructor
    · rintro (⟨i, hi, h | ⟨k, hk, hw⟩⟩ | ⟨i, hi, h | ⟨k, hk, hw⟩⟩)
      · exact ⟨i, hi, .inl (.inl h)⟩
      · exact ⟨i, hi, .inr ⟨k, .inl hk, hw⟩⟩
      · exact ⟨i, hi, .inl (.inr h)⟩
      · exact ⟨i, hi, .inr ⟨k, .inr hk, hw⟩⟩
    · rintro ⟨i, hi, (h | h) | ⟨k, hk | hk, hw⟩⟩
      · exact .inl ⟨i, hi, .inl h⟩
      · exact .inr ⟨i, hi, .inl h⟩
      · exact .inl ⟨i, hi, .inr ⟨k, hk, hw⟩⟩
      · exact .inr ⟨i, hi, .inr ⟨k, hk, hw⟩⟩
  have hrec : ∀ g : Bool, g = (A.global || B.global) →
      RecordRep nodes heap ps ws ⟨r0, s1, s2, s3, s4, g⟩ ⟨C, T, F, A.reads ++ B.reads, g⟩ ∧
        ARec.Same ⟨C, T, F, A.reads ++ B.reads, g⟩ (ARec.join eqv A B) := by
    intro g hg
    refine ⟨⟨hC, ⟨_, hs1r, hT⟩, ⟨_, hs2r, hF⟩, ⟨_, _, hs3r, hs4r, ?_, hreads⟩, rfl⟩, hCs, ?_, ?_,
      fun _ => Iff.rfl, hg⟩
    · intro i hi
      rcases (mem_idUnion.mp hi) with h | h
      · exact hlt i h
      · exact hlt' i h
    · simpa [ARec.join] using hTm
    · simpa [ARec.join] using hFm
  by_cases hgl : a.global = true
  · simp only [hgl, ↓reduceIte, spec_ok]
    exact ⟨_, (hrec true (by rw [← hag, hgl]; rfl)).1, (hrec true (by rw [← hag, hgl]; rfl)).2,
      hl3, hl4⟩
  · simp only [hgl, Bool.false_eq_true, ↓reduceIte, spec_ok]
    have hgf : a.global = false := by simpa using hgl
    have h := hrec b.global (by rw [← hag, ← hbg, hgf]; rfl)
    exact ⟨_, h.1, h.2, hl3, hl4⟩

/-- `Record::same_late` on a heap whose ids are one to one: whether the records stand for the same
outcomes and the same elements, the parts that a late read takes. -/
theorem record_same_late_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ps ps' : List Place} {ws ws' : eval.query.ways.Ways} (hw : WfHeap nodes heap)
    {a b : eval.query.table.Record} {A B : ARec}
    (ha : RecordRep nodes heap ps ws a A) (hb : RecordRep nodes heap ps' ws' b B) :
    eval.query.table.Record.same_late a b ⦃ r =>
      r = true ↔ ARep.Same A.rep B.rep ∧ ∀ t, t ∈ A.elems ↔ t ∈ B.elems ⦄ := by
  obtain ⟨harep, ⟨ts, hts, htf⟩, -⟩ := ha
  obtain ⟨hbrep, ⟨ts', hts', htf'⟩, -⟩ := hb
  have thunkInj : ∀ i j t, ThunkRep nodes heap i t → ThunkRep nodes heap j t → i = j :=
    fun i j t hi hj => hw.2.2.2.2.1 i j t hi hj
  unfold eval.query.table.Record.same_late
  obtain ⟨x1, h1, h1v⟩ := spec_imp_exists (rep_same_spec hw harep hbrep)
  rw [h1, bind_ok]
  cases x1 with
  | false =>
    have : ¬ ARep.Same A.rep B.rep := fun h => by cases h1v.mpr h
    simp [this]
  | true =>
    simp only [↓reduceIte]
    refine spec_mono (idSet_same_values thunkRep_fun' thunkInj hts hts' htf htf') fun r h => ?_
    rw [h]
    simp [h1v.mp rfl]

end Lemma.Link.QueryTable
